param(
    [string]$Source = (Join-Path $PSScriptRoot 'Erdos100Restricted.lean'),
    [string]$BuildDirectory = (Join-Path $PSScriptRoot '.build'),
    [string]$FormalConjecturesCheckout,
    [string]$LeanBinDirectory
)

$ErrorActionPreference = 'Stop'
$workspace = Split-Path -Parent $PSScriptRoot
if (-not $FormalConjecturesCheckout) {
    $FormalConjecturesCheckout = Join-Path $workspace 'open-math-agents/.oma/formal-conjectures'
}
if (-not $LeanBinDirectory) {
    $LeanBinDirectory = Join-Path $workspace '.lean-runtime/elan/toolchains/leanprover--lean4---v4.33.1/bin'
}
$project = (Resolve-Path -LiteralPath $FormalConjecturesCheckout).Path
$bin = (Resolve-Path -LiteralPath $LeanBinDirectory).Path
$lean = Join-Path $bin 'lean.exe'
$lake = Join-Path $bin 'lake.exe'
$sourcePath = (Resolve-Path -LiteralPath $Source).Path
$statement = 'FormalConjectures/ErdosProblems/100.lean'
$fcPin = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
$mathlibPin = '0df444a360eaa60ab8c11dca51a86af692955474'

if ((& git -C $project rev-parse HEAD) -ne $fcPin) { throw 'Formal Conjectures pin differs.' }
if ((& git -C (Join-Path $project '.lake/packages/mathlib') rev-parse HEAD) -ne $mathlibPin) {
    throw 'Mathlib pin differs.'
}
& git -C $project diff --quiet HEAD -- $statement
if ($LASTEXITCODE -ne 0) { throw 'The pinned statement has local changes.' }
$version = & $lean --version
if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.33\.1,') {
    throw 'Lean 4.33.1 is required.'
}
"Formal Conjectures $fcPin"
"Mathlib $mathlibPin"
$version

New-Item -ItemType Directory -Path $BuildDirectory -Force | Out-Null
$build = (Resolve-Path -LiteralPath $BuildDirectory).Path
$statementObject = Join-Path $build 'FormalConjectures/ErdosProblems/100.olean'
$statementSource = Join-Path $project $statement
New-Item -ItemType Directory -Path (Split-Path -Parent $statementObject) -Force | Out-Null

$oldPath = $env:PATH
$oldLeanPath = $env:LEAN_PATH
$oldEncoding = [Console]::OutputEncoding
Push-Location $project
try {
    [Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
    $env:PATH = "$bin;$oldPath"
    $env:LEAN_PATH = ''
    $leanPath = & $lake env | Where-Object { $_.StartsWith('LEAN_PATH=') }
    if ($LASTEXITCODE -ne 0 -or -not $leanPath) { throw 'Lake environment unavailable.' }
    $env:LEAN_PATH = "$build;$($leanPath.Substring(10))"

    if (-not (Test-Path -LiteralPath $statementObject)) {
        & $lean "--root=$project" -o $statementObject $statementSource
        if ($LASTEXITCODE -ne 0) { throw 'Lean failed to build the pinned statement.' }
    }

    $hash = (Get-FileHash -Algorithm SHA256 -LiteralPath $sourcePath).Hash
    "SHA256 $($hash.ToLowerInvariant()) $sourcePath"
    $sourceRoot = Split-Path -Parent $sourcePath
    $result = & $lean "--root=$sourceRoot" $sourcePath
    $result
    if ($LASTEXITCODE -ne 0) { throw 'Lean failed to check the proof.' }
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $sourcePath).Hash -ne $hash) {
        throw 'The proof source changed while Lean ran.'
    }

    $declarations = @(
        'card_distinctDistancesFrom_le_diam',
        'card_filter_dist_le_two',
        'card_le_two_mul_card_distinctDistancesFrom_add_one',
        'half_card_sub_one_le_diam_of_subset_sphere',
        'exists_mem_injOn_dist_of_collinear',
        'card_sub_one_le_diam_of_collinear'
    )
    $allowedAxioms = @('propext', 'Classical.choice', 'Quot.sound')
    $report = $result -join "`n"
    foreach ($declaration in $declarations) {
        $qualified = [regex]::Escape("Erdos100.Restricted.$declaration")
        $audit = [regex]::Match($report, "'$qualified' depends on axioms: \[(.*?)\]", 'Singleline')
        if (-not $audit.Success) { throw "Missing axiom audit for $declaration." }
        $axioms = $audit.Groups[1].Value -split ',\s*'
        if ($axioms | Where-Object { $_ -notin $allowedAxioms }) {
            throw "Unexpected axioms for ${declaration}: $axioms"
        }
    }
    'Lean kernel and axiom audit accepted.'
}
finally {
    Pop-Location
    $env:PATH = $oldPath
    $env:LEAN_PATH = $oldLeanPath
    [Console]::OutputEncoding = $oldEncoding
}
