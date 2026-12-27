# Verify the base, the exact upstream sources and the bounded torsion application.
param(
    [string]$Mathlib = 'D:\Lean\cjt4-mathlib',
    [string]$Lean = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.34.0\bin\lean.exe"
)
$ErrorActionPreference = 'Stop'
& "$PSScriptRoot\verify.ps1" -Mathlib $Mathlib -Lean $Lean
$oldPath = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    $lib = @($PSScriptRoot,"$Mathlib\.lake\build\lib\lean")
    foreach ($p in (Get-ChildItem -LiteralPath "$Mathlib\.lake\packages" -Directory)) {
        $lib += "$($p.FullName)\.lake\build\lib\lean"
    }
    $env:LEAN_PATH = $lib -join [IO.Path]::PathSeparator
    foreach ($entry in Get-Content -LiteralPath 'PFR-hashes.txt') {
        $digest, $module = $entry -split ' '
        $path = $module.Replace('.', '/')
        if ((Get-FileHash -LiteralPath "$path.lean" -Algorithm SHA256).Hash -ne $digest) {
            throw "Hash mismatch for $module"
        }
        Write-Output "Checking $module"
        & $Lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -DwarningAsError=true -o "$path.olean" "$path.lean"
        if ($LASTEXITCODE -ne 0) { throw "Verification failed for $module" }
    }
    & $Lean --version
    foreach ($file in 'Erdos82.lean','Erdos82PFR.lean','PFR-hashes.txt') {
        Write-Output "$file SHA256 $((Get-FileHash -LiteralPath $file -Algorithm SHA256).Hash)"
    }
    & $Lean -j2 -DwarningAsError=true Erdos82PFR.lean
    $code = $LASTEXITCODE
    Write-Output "Lean exit code $code"
    if ($code -ne 0) { throw 'Application verification failed.' }
} finally {
    Pop-Location
    $env:LEAN_PATH = $oldPath
}

