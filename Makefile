# NG2 reproduction. Requires: Coq 8.20.1, Python >= 3.10, pdflatex, pdftotext, sha256sum.
PY ?= python3
.PHONY: all coq check paper manifest verify
all: coq check paper verify

coq:
	$(MAKE) -C coq

check:
	$(PY) -I check/ng2_check.py > build_check_1.tmp
	cmp build_check_1.tmp check/results.json
	$(PY) -I -O check/ng2_check.py > build_check_2.tmp
	cmp build_check_2.tmp check/results.json
	rm -f build_check_1.tmp build_check_2.tmp

paper:
	mkdir -p build
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../build ng2.tex >/dev/null
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../build ng2.tex >/dev/null
	pdftotext build/ng2.pdf build/fresh.txt
	pdftotext paper/ng2.pdf build/shipped.txt
	cmp build/fresh.txt build/shipped.txt
	! grep -q '??' build/fresh.txt

manifest:
	find . -type f ! -name MANIFEST.sha256 ! -path './build/*' ! -path './.git/*' ! -path './coq/assumptions.log' ! -path './coq/coqchk.log' ! -name '.lia.*' ! -name '.nia.*' ! -name '*.vo' ! -name '*.vok' ! -name '*.vos' ! -name '*.glob' ! -name '.*.aux' ! -name '*.tmp' | LC_ALL=C sort | xargs sha256sum > MANIFEST.sha256

verify:
	@mkdir -p build
	sha256sum -c MANIFEST.sha256
	@find . -type f ! -name MANIFEST.sha256 ! -path './build/*' ! -path './.git/*' ! -path './coq/assumptions.log' ! -path './coq/coqchk.log' ! -name '.lia.*' ! -name '.nia.*' ! -name '*.vo' ! -name '*.vok' ! -name '*.vos' ! -name '*.glob' ! -name '.*.aux' ! -name '*.tmp' | LC_ALL=C sort | sed 's|^\./||' > build/.found 2>/dev/null || true
	@sed 's/^[0-9a-f]*  \.\///' MANIFEST.sha256 | LC_ALL=C sort | diff - build/.found
