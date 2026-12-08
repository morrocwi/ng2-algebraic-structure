# NG2 final supplement — frozen acceptance criteria
Runtime UTC freeze: 2026-12-08T17:16:39Z (container clock; not an external timestamp).
Scope: exact finite mathematical diagnostics, not formal proof or physical data. Preserve historical results separately. No tolerance or floats.
- Enumerate all connected labelled simple graphs with 2–5 vertices, seed e0. Require counts 1,4,38,728 and 27 distinct cyclic polynomials. Require exact Gram/intertwining/annihilation and Reader inversion for each graph.
- P4: require published eight records, determinant 1, coefficients (0,-4,10,-6,1), field-sector identity and independence, source embedding.
- Require fixed-seed order collision and skew spoof, with exact polynomials and true skew moments.
- Require zero-seed and rank-deficient cases; require an exact rational isometry fixture with nonintegral entries.
- Normal and optimized runs must produce identical JSON; checks use explicit exceptions, not assert.
No criteria changes after execution; any failure remains recorded. No repository dependency or Coq acceptance claim.
