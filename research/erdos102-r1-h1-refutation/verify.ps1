param(
    [Parameter(Mandatory)] [string] $FormalConjectures,
    [string] $Lean = 'lean'
)

$ErrorActionPreference = 'Stop'
$upstream = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
$formal = (Resolve-Path -LiteralPath $FormalConjectures).Path
$reduction = Join-Path $upstream 'reductions/Erdos102.erdos_102.R1.lean'
$source = Join-Path $formal 'FormalConjectures/ErdosProblems/102.lean'
$proof = Join-Path $PSScriptRoot 'Erdos102R1H1Refutation.lean'

if ((git -C $formal rev-parse HEAD) -ne '9097e2f90e66d2f6244209cb1c07f7120d17ec53') {
    throw 'Formal Conjectures revision differs from the pinned revision.'
}
if ((git -C "$formal/.lake/packages/mathlib" rev-parse HEAD) -ne
    '0df444a360eaa60ab8c11dca51a86af692955474') {
    throw 'Mathlib revision differs from the pinned revision.'
}
if ((git -C $upstream hash-object --no-filters -- $reduction) -ne
    'fecc9d0002d7e09281b2e64adf369968d300ce57') {
    throw 'The landed reduction differs from the checked file.'
}
if ((& $Lean --version) -notmatch 'Lean \(version 4\.33\.1,') {
    throw 'Lean 4.33.1 is required.'
}

$work = Join-Path ([IO.Path]::GetTempPath()) ('erdos102-lean-' + [guid]::NewGuid())
New-Item -ItemType Directory -Path "$work/FormalConjectures/ErdosProblems", `
    "$work/OMAReductions" | Out-Null
$libraries = Get-ChildItem -Directory -LiteralPath "$formal/.lake/packages" |
    ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
    Where-Object { Test-Path -LiteralPath $_ }
$priorPath = $env:LEAN_PATH
$env:LEAN_PATH = (@($work, "$formal/.lake/build/lib/lean") + $libraries) -join [IO.Path]::PathSeparator
try {
    & $Lean "--root=$formal" -o "$work/FormalConjectures/ErdosProblems/102.olean" $source
    if ($LASTEXITCODE -ne 0) { throw 'The original source did not compile.' }
    $parentModule = "$work/OMAReductions/R_Erdos102_erdos_102_R1"
    Copy-Item -LiteralPath $reduction -Destination "$parentModule.lean"
    & $Lean "--root=$work" -o "$parentModule.olean" "$parentModule.lean"
    if ($LASTEXITCODE -ne 0) { throw 'The landed reduction did not compile.' }
    $audit = & $Lean -DautoImplicit=false $proof
    $exitCode = $LASTEXITCODE
    $audit
    if ($exitCode -ne 0 -or -not ($audit -match '\[propext, Classical\.choice, Quot\.sound\]')) {
        throw 'The final Lean proof or axiom audit failed.'
    }
} finally {
    $env:LEAN_PATH = $priorPath
}
