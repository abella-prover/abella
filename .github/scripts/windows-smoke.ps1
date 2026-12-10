# Smoke test the built executables from paths containing spaces,
# which is where Windows shell quoting (recursive .thc compiles,
# abella_doc's prover subprocess) and makefile generation break.
$ErrorActionPreference = "Stop"

$bin = Join-Path $PWD "_build/default/bin"
$abella = Join-Path $bin "abella.exe"
$doc = Join-Path $bin "abella_doc.exe"
$dep = Join-Path $bin "abella_dep.exe"
foreach ($exe in @($abella, $doc, $dep)) {
  if (-not (Test-Path $exe)) { throw "missing executable $exe" }
}

$dir = Join-Path $env:RUNNER_TEMP "abella smoke test"
$sub = Join-Path $dir "sub dir"
New-Item -ItemType Directory -Force -Path $sub | Out-Null

Set-Content -Path (Join-Path $sub "lib.thm") -Value @'
Kind dirtype type.
Type z dirtype.
Theorem lib_ok : true.
intros. search.
'@

Set-Content -Path (Join-Path $dir "main.thm") -Value @'
Import "sub dir/lib".
Theorem main_ok : true.
intros. search.
'@

& $abella (Join-Path $dir "main.thm")
if ($LASTEXITCODE -ne 0) { throw "abella failed on a spaced import path" }
if (-not (Test-Path (Join-Path $sub "lib.thc"))) {
  throw "lib.thc was not created beside the imported source"
}

& $dep -c -o (Join-Path $dir "deps.mk") (Join-Path $dir "main.thm")
if ($LASTEXITCODE -ne 0) { throw "abella_dep failed" }
$mk = Get-Content -Raw (Join-Path $dir "deps.mk")
if (-not $mk.Contains("sub\ dir/lib.thc")) {
  throw "deps.mk does not contain the escaped spaced path:`n$mk"
}

& $doc (Join-Path $dir "main.thm")
if ($LASTEXITCODE -ne 0) { throw "abella_doc failed on a spaced path" }
if (-not (Test-Path (Join-Path $dir "main.html"))) {
  throw "abella_doc did not create main.html"
}

Write-Host "windows smoke test ok"
