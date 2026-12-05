#Requires -Version 7.4

[CmdletBinding()]
param(
    [string]$Repository,
    [string]$FormalConjectures,
    [string]$BuildDirectory,
    [string]$Lake = 'lake'
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true

$pinnedCommit = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
$statementBlob = '7848f637aa47cf2e40439a9a4881fbf28664ea3e'
$statementModule = 'OMAStatements/S_opg_erdos_posa_property_for_long_directed_cycles'

if (!$Repository) {
    $Repository = git -C $PSScriptRoot rev-parse --show-toplevel
}
$Repository = (Resolve-Path -LiteralPath $Repository).Path
if (!$FormalConjectures) {
    $FormalConjectures = Join-Path $Repository '.oma/formal-conjectures'
}
$FormalConjectures = (Resolve-Path -LiteralPath $FormalConjectures).Path
if ((git -C $FormalConjectures rev-parse HEAD) -ne $pinnedCommit) {
    throw "Expected formal-conjectures at $pinnedCommit."
}
if (!$BuildDirectory) {
    $BuildDirectory = Join-Path $PSScriptRoot '.build'
}
New-Item -ItemType Directory -Path $BuildDirectory -Force | Out-Null
$BuildDirectory = (Resolve-Path -LiteralPath $BuildDirectory).Path

$sourceRoot = Join-Path $BuildDirectory 'src'
$statementSource = Join-Path $sourceRoot "$statementModule.lean"
$statementObject = Join-Path $BuildDirectory "$statementModule.olean"
New-Item -ItemType Directory -Force (Split-Path $statementSource), (Split-Path $statementObject) |
    Out-Null
git -C $Repository cat-file blob $statementBlob > $statementSource
if ((git hash-object --no-filters $statementSource) -ne $statementBlob) {
    throw 'The registered statement prerequisite has an unexpected hash.'
}

$lakePath = (Get-Command $Lake -CommandType Application).Source
$leanName = if ($IsWindows) { 'lean.exe' } else { 'lean' }
$leanPath = Join-Path (Split-Path $lakePath) $leanName
$pwshPath = (Get-Process -Id $PID).Path
$savedLeanPath = $env:LEAN_PATH

Push-Location $FormalConjectures
try {
    if ((& $leanPath --version) -notmatch 'version 4\.33\.1,') {
        throw 'Expected Lean 4.33.1 from the pinned formal-conjectures toolchain.'
    }
    $libraryPath = & $lakePath env $pwshPath -NoProfile -Command '$env:LEAN_PATH'
    $env:LEAN_PATH = $BuildDirectory + [IO.Path]::PathSeparator + $libraryPath

    & $leanPath "--root=$sourceRoot" -o $statementObject $statementSource
    foreach ($module in 'RootedPacking', 'GuardedCycles', 'Bandwidth') {
        $source = Join-Path $PSScriptRoot "$module.lean"
        $object = Join-Path $BuildDirectory "$module.olean"
        & $leanPath "--root=$PSScriptRoot" -o $object $source
    }

    $auditLines = & $leanPath "--root=$PSScriptRoot" (Join-Path $PSScriptRoot 'Audit.lean')
    $auditLines | Write-Output
    $audits = [regex]::Matches(($auditLines -join "`n"), 'depends on axioms: \[([^\]]*)\]')
    if ($audits.Count -ne 6) {
        throw 'Expected an axiom audit for six declarations.'
    }
    foreach ($audit in $audits) {
        foreach ($axiom in $audit.Groups[1].Value.Split(',')) {
            if ($axiom.Trim() -notin 'propext', 'Classical.choice', 'Quot.sound') {
                throw "Unexpected axiom $axiom."
            }
        }
    }
} finally {
    $env:LEAN_PATH = $savedLeanPath
    Pop-Location
}
