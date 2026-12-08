# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
# Toolchain: The Coq Proof Assistant 8.20.1 (stdlib only: QArith, Qcanon, ZArith, Lists).
COQC ?= coqc
COQCHK ?= coqchk
COQFLAGS := -Q . NG2
MODS := NG2Base NG2Sqrt2 NG2Root NG2Obstruct NG2Reader NG2Recon NG2Instances

.PHONY: all compile assumptions check clean

all: compile assumptions check

compile: $(MODS:%=%.vo)

%.vo: %.v
	$(COQC) $(COQFLAGS) $<

NG2Sqrt2.vo: NG2Base.vo
NG2Root.vo: NG2Base.vo NG2Sqrt2.vo
NG2Obstruct.vo: NG2Root.vo
NG2Reader.vo: NG2Base.vo
NG2Recon.vo: NG2Base.vo
NG2Instances.vo: NG2Root.vo NG2Obstruct.vo NG2Reader.vo NG2Recon.vo

# Print Assumptions gate: every block must read "Closed under the global context".
assumptions: compile
	$(COQC) $(COQFLAGS) Assumptions.v > assumptions.log 2>&1
	@n=$$(grep -c '^Print Assumptions' Assumptions.v); \
	 c=$$(grep -c '^Closed under the global context$$' assumptions.log); \
	 l=$$(wc -l < assumptions.log); \
	 echo "Print Assumptions: $$c/$$n closed ($$l log lines)"; \
	 test "$$n" -gt 0 && test "$$c" -eq "$$n" && test "$$l" -eq "$$n"

# Independent kernel re-check of every compiled module.
check: compile
	$(COQCHK) -o -silent $(COQFLAGS) $(MODS:%=NG2.%) > coqchk.log 2>&1; s=$$?; cat coqchk.log; exit $$s
	@grep -q '^\* Axioms: <none>' coqchk.log || { echo 'coqchk: axioms present'; exit 1; }
	@! grep -E 'relying on|assumed' coqchk.log | grep -v '<none>' || { echo 'coqchk: bypassed checks'; exit 1; }
	@echo 'coqchk: all modules checked, no axioms, no bypassed checks'

clean:
	rm -f .lia.* .nia.* *.vo *.vok *.vos *.glob .*.aux assumptions.log coqchk.log Assumptions.vo
