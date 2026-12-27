# Recheck the single Lean source against the local, precompiled mathlib tree.
# Run from PowerShell with: .\verify.ps1
param(
    [string]$Mathlib = 'D:\Lean\cjt4-mathlib',
    [string]$Lean = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.34.0\bin\lean.exe"
)
$ErrorActionPreference = 'Stop'
if (-not (Test-Path -LiteralPath $Lean -PathType Leaf)) {
    throw 'Set -Lean to the Lean 4.34.0 executable, or run lake env lean Erdos82.lean in the Lake project.'
}
if (-not (Test-Path -LiteralPath "$Mathlib\.lake\build\lib\lean\Mathlib" -PathType Container)) {
    throw 'Set -Mathlib to a compiled checkout of mathlib v4.34.0.'
}
$source = Join-Path $PSScriptRoot 'Erdos82.lean'
$oldPath = $env:LEAN_PATH
try {
    $lib = @("$Mathlib\.lake\build\lib\lean")
    foreach ($p in (Get-ChildItem -LiteralPath "$Mathlib\.lake\packages" -Directory)) {
        $lib += "$($p.FullName)\.lake\build\lib\lean"
    }
    $env:LEAN_PATH = $lib -join [IO.Path]::PathSeparator
    $version = & $Lean --version
    Write-Output $version
    if ($version -notmatch 'version 4\.34\.0,') { throw 'Expected Lean 4.34.0.' }
    Write-Output "Source SHA256 $((Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash)"
    Write-Output 'Checking Erdos82.lean with warnings treated as errors'
    Push-Location -LiteralPath $PSScriptRoot
    try {
        & $Lean -j4 -DwarningAsError=true -o Erdos82.olean Erdos82.lean
        $code = $LASTEXITCODE
    } finally {
        Pop-Location
    }
    Write-Output "Lean exit code $code"
    if ($code -ne 0) { throw 'Lean verification failed.' }
} finally {
    $env:LEAN_PATH = $oldPath
}
