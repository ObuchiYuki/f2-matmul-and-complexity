# Multiplicative complexity of matrix multiplication over F_2 exceeds 2n² for all n ≥ 400

Mathematical core of the note. The derivations were developed with AI assistance and checked by AI models of two different families.

## 0. Model, notation, results

### 0.1 Model

An XOR–AND circuit on inputs x_1, …, x_m over F_2 is a sequence of AND gates g_1, …, g_s. Each gate is g_i = a_i · b_i, where a_i and b_i are affine functions over F_2 of the inputs and of g_1, …, g_{i−1}. Each output is such an affine function as well. XOR gates and constants are free. Depth and the degree of intermediate results are unrestricted. A circuit computes a map F: F_2^m → F_2^r if it agrees with F as a function on all 2^m inputs. L(F) is the least number s of AND gates over all circuits that compute F. A set of functions is read as the map whose outputs are those functions.

### 0.2 Matrix spaces

- ⟨A, B⟩ := Σ_{i,j} A_ij B_ij is the trace pairing on F_2^{a×c}. For a subspace V, V^⊥ is its orthogonal complement. We use (V ∩ V′)^⊥ = V^⊥ + V′^⊥ and dim(K ∩ V^⊥) = dim K − dim V + dim(K^⊥ ∩ V).
- The inner dimension n is fixed. X is an a×n matrix of variables and Y is an n×c matrix of variables. For C ∈ F_2^{a×c}, put f_C(X, Y) := ⟨C, XY⟩ = Σ_{i,k,j} C_ij X_ik Y_kj.
- For a subspace K ⊆ F_2^{a×c}, F_K is the map whose outputs are the f_C for C in a basis of K. Put L(K) := L(F_K). This does not depend on the basis, because XOR is free.
- MM_n is n×n matrix multiplication over F_2, so MM_n = F_K with a = c = n and K = F_2^{n×n}. We write N := n².
- Row functionals are vectors m ∈ F_2^a; they act by C ↦ m^T C. Column functionals are vectors ν ∈ F_2^c; they act by C ↦ Cν.
  - m is dead in K if m^T C = 0 for all C ∈ K, and alive otherwise. The same holds for ν with Cν. Dead row and column functionals form subspaces. A_K and B_K denote their dimensions, written A, B.
  - Passing to a subspace can only add dead functionals.
- For a space M of row functionals, put K[M] := {C ∈ K : m^T C = 0 for all m ∈ M}. For a space Q of column functionals, put K⟨Q⟩ := {C ∈ K : CQ = 0}.
- M ⊗ F_2^c denotes the span of the matrices m w^T (m ∈ M), that is, the matrices whose column space lies in M. F_2^a ⊗ Q denotes the matrices whose row space lies in Q.
  - Since ⟨C, m w^T⟩ = m^T C w, we have K[M] = K ∩ (M ⊗ F_2^c)^⊥ and K⟨Q⟩ = K ∩ (F_2^a ⊗ Q)^⊥.
- Put d_M := dim(K^⊥ ∩ (M ⊗ F_2^c)) and d′_Q := dim(K^⊥ ∩ (F_2^a ⊗ Q)). The space K is always clear from context.
- Square case: let a = c = n, codim K = t and dim M = s. Then

      dim K[M] = n(n − s) − t + d_M,

  and the row-evaluation map C ↦ (m ↦ m^T C) on K has kernel K[M] and image of dimension ns − d_M. Columns are symmetric.
- The weight of a row functional m in K is dim(m^T K) = dim K − dim K[⟨m⟩]. The weight of a column functional ν is dim(Kν). A functional is alive exactly when its weight is positive. Passing to a subspace of codimension c lowers each weight by at most c.
- λ := log_2(4/3). Logarithms are to base 2.

### 0.3 Results

Theorem 1 (headline). For every integer n ≥ 10^6, L(MM_n) > (2 + 1/128)·n² = (257/128)·n².

Theorem 2 (explicit linear excess). For every integer n ≥ 400, L(MM_n) ≥ 2n² + ⌊n/100⌋ + 1.

Theorem 3 (moderate thresholds). L(MM_n) > (2 + 1/1400)n² for n ≥ 1,200. L(MM_n) > (2 + 1/400)n² for n ≥ 2,500. L(MM_n) > (2 + 1/300)n² for n ≥ 10,000. L(MM_n) > (2 + 1/280)n² for n ≥ 20,000. L(MM_n) > (2 + 1/270)n² for n ≥ 200,000.

Baseline. The quadratic forms f_C (C ≠ 0) are linearly independent modulo affine functions, so L(MM_n) ≥ n². The lemmas of Sections 1–2 already give more: Lemma 2.1 applied to K = F_2^{n×n} (d = n², γ = n) gives L(MM_n) ≥ n·chain(K) ≥ n(2n − 1) = 2n² − n, essentially the number m = 2n² of inputs. Theorems 1–3 are to be read against this baseline 2n² − n. Theorem 1 gives L(MM_n) > (257/256)·m.

Restricted models. In bilinear and in quadratic circuits (every product gate multiplies two linear forms of the inputs), stronger bounds are known for n×n matrix multiplication over GF(2): 2.5n² − O(n log n) (Bshouty) and 3n² − o(n²) (Shpilka); Bläser proved 5/2·n² − 3n for bilinear and algebraic multiplicative complexity over arbitrary fields. These bounds do not reach general XOR–AND circuits over F_2. In the general model an AND gate may multiply intermediate results of any degree. Strassen's reduction of general circuits for quadratic maps to quadratic ones is not known to apply over F_2, and over F_2 the quadratic optimum can fail: explicit quadratic maps with multiplicative complexity smaller than their quadratic-circuit complexity are recorded in a public note (repository `quadratic-mc-gap`, an example with 6 < 7).

Explicit functions. For other explicit multi-output functions with m inputs, multiplicative complexity at least 2m − 3 is known (Boyar–Find, Theorem 5). Measured against the number of inputs, Theorem 1 (about 1.004·m) is therefore not a record ratio. The interest of the results is that they concern matrix multiplication in the general model.

Related work. Lower bounds of order 2n² and above for n×n matrix multiplication over GF(2) are known in restricted models:
- Brockett–Dobkin's 2n² − 1 for bilinear circuits;
- Lafon–Winograd's 2n² − 1 for quadratic circuits;
- Bshouty's 2.5n² − O(n log n) and Shpilka's 3n² − o(n²), for bilinear and quadratic circuits over GF(2);
- Bläser's 5/2·n² − 3n for bilinear and algebraic multiplicative complexity over arbitrary fields.

These models compute formal polynomials with products of linear forms. Over finite fields, Strassen's reduction from general straight-line programs to quadratic ones is not known to apply. Boyar and Find (TCS 2018, Sec. 4) record as open whether quadratic circuits are optimal for multi-output quadratic Boolean functions over F_2; Mirwald and Schnorr (1992) settled the one- and two-output cases. For the Boolean XOR–AND model, the exact value 7 for the 2×2 product appears in a 2026 unrefereed, AI-produced note (Tulsyan). Exact values for small polynomial products appear in Morse (arXiv:2608.30238) and Alhodali–Morse (arXiv:2611.15992). For explicit multi-output functions in the general model, the best bound relative to the number of inputs N that we found is 2N − 3 (Boyar–Find, Theorem 5); Häner (arXiv:2307.07424) shows it is tight. In our search (arXiv, ECCC via web search, Zenodo, DBLP-style web search, and the citation lists of Boyar–Find, Mirwald–Schnorr, Shpilka and Bshouty, as of 2026-12-03) we found no published lower bound on the number of AND gates for n×n matrix multiplication over GF(2) in the unrestricted XOR–AND model, for general n, beyond the dimension bound n². We also found none of the form (2 + c)n². We do not claim the search was exhaustive, and no priority is claimed.

Spiizer (arXiv:2611.23622, 2026) studies partial homogenization of arithmetic circuits for quadratic maps over fields, with formal-polynomial semantics. As far as we read it, it does not treat Boolean evaluation over F_2 (x² = x) or general XOR–AND circuits, and it does not transfer Shpilka's bound to the model of this note.

All three theorems keep the exponent 2: they improve only the constant, or a lower-order term, in front of n². Section 11 lists every qualification.

## 1. Circuit lemmas

Lemma 1.1 (restriction to a subspace). If K′ ⊆ K, then L(K′) ≤ L(K).

Proof. Each output of F_{K′} is an F_2-linear combination of outputs of F_K, so it is a free XOR of them. ∎

Lemma 1.2 (last gate). Let n ≥ 1 and K ≠ 0. Then K has a hyperplane H with L(K) ≥ 1 + L(H).

Proof.
1. For C ≠ 0, the polynomial f_C is multilinear and has the monomial X_ik Y_kj with coefficient C_ij. So it has degree 2. Multilinear representations of functions on the cube are unique, so f_C is not affine. Hence L(K) ≥ 1.
2. Take an optimal circuit and let g be its last AND gate. No other gate uses g. Each output f_{C_i} (C_i a basis of K) is ε_i g + φ_i, where φ_i is computed by the other s − 1 gates. The map C = Σ c_i C_i ↦ Σ c_i ε_i is a linear functional ε on K.
3. Let H be ker ε if ε ≠ 0, and any hyperplane otherwise. Every f_C with C ∈ H equals Σ c_i φ_i, which is computed without g. So L(H) ≤ L(K) − 1. ∎

Lemma 1.3 (substitution). Split the inputs as (v_1, …, v_m; y). Let F be a finite set of functions of y alone. For q = 1, …, r, let g_q = Σ_i v_i ℓ_{q,i}(y) + ψ_q(y), where the ℓ_{q,i} are affine in y and the ψ_q are arbitrary functions of y. Suppose the vectors ℓ_i := (ℓ_{1,i}, …, ℓ_{r,i}) (i = 1, …, m) are linearly independent modulo constant vectors: no nontrivial combination Σ λ_i ℓ_i is a constant vector. Then

    L(F ∪ {g_1, …, g_r}) ≥ L(F) + m.

Proof. Induction on m; the case m = 0 is clear. Let m ≥ 1 and take an optimal circuit.

1. Some AND gate has an input whose expression contains a v-variable. Otherwise every AND gate computes a function of y alone. Then each g_q has the form Σ_i β_{q,i} v_i + (function of y) with constant β. Comparing g(v + e_i, y) − g(v, y) gives ℓ_{q,i} ≡ β_{q,i}, so ℓ_1 is a constant vector. This contradicts independence.
2. Let G be the first such gate in topological order. Its input is a = Σ_i α_i v_i + κ(y) with α ≠ 0. Here κ is computed from the inputs y and from earlier gates, which are functions of y by the choice of G.
3. Pick i_0 with α_{i_0} = 1 and fix v_{i_0} := Σ_{i≠i_0} α_i v_i + κ(y). This makes a ≡ 0, so G computes 0 and can be removed. The result is a circuit on (v′, y) with one AND gate fewer.
4. The functions in F are unchanged. Each g_q becomes Σ_{i≠i_0} v_i (ℓ_{q,i} + α_i ℓ_{q,i_0}) + ψ′_q(y), with ψ′_q = κ ℓ_{q,i_0} + ψ_q.
5. The new vectors ℓ_i + α_i ℓ_{i_0} (i ≠ i_0) are independent modulo constants. A relation Σ λ_i (ℓ_i + α_i ℓ_{i_0}) = const would be a nontrivial relation among the old vectors.
6. By induction, L(F ∪ {g}) − 1 ≥ L(F) + m − 1. ∎

Definition (moves). Let K ⊆ F_2^{a×c} and let the inner dimension be n.
- Move P(M, Q): M is a p-dimensional space of row functionals and Q is a q-dimensional space of column functionals, with p + q ≥ 1.
  - Put K^0 := {C ∈ K : m^T C ν = 0 for all m ∈ M, ν ∈ Q}.
  - The move is valid if every nonzero m ∈ M is alive in K^0 and every nonzero ν ∈ Q is alive in K^0.
  - Its destination is K_{M,Q} := {C ∈ K : M^T C = 0, CQ = 0}.
  - It drops p + q directions.
  - If Q = 0 or M = 0, then K^0 = K, so validity says that M (or Q) meets the dead space of K only in 0.
- Move F: pass to any subspace; it drops no directions.

Lemma 1.4 (soundness of P). If P(M, Q) is valid, then L(K) ≥ n(p + q) + L(K_{M,Q}).

Proof.
1. Change bases of F_2^a and F_2^c so that M reads rows 1..p and Q reads columns 1..q. This changes X and Y by invertible linear maps, which are free. Now K^0 = {C ∈ K : C_ij = 0 for i ≤ p, j ≤ q}, and K_{M,Q} ⊆ K^0 consists of the C ∈ K that vanish on rows ≤ p and columns ≤ q.
2. Let the v-variables be X_ik (i ≤ p) and Y_kj (j ≤ q), n(p + q) in all. Let y be the rest. For C ∈ K^0,

       f_C = Σ_{i≤p,k} X_ik (Σ_{j>q} C_ij Y_kj) + Σ_{j≤q,k} Y_kj (Σ_{i>p} C_ij X_ik) + (terms in y only).

   There is no product of two v-variables because C_ij = 0 for i ≤ p, j ≤ q. For C ∈ K_{M,Q}, f_C is a function of y.
3. Apply Lemma 1.3 with F = F_{K_{M,Q}} and g_q = f_{C_q}, where the C_q form a basis of a complement of K_{M,Q} in K^0. The X-coefficients are homogeneous linear forms in Y and the Y-coefficients are homogeneous linear forms in X. So a relation modulo constants splits into an X-part and a Y-part, each equal to 0.
4. The X-part of a relation with coefficients λ_ik is zero iff, for every k, the functional m_k := Σ_i λ_ik e_i ∈ M satisfies m_k^T C = 0 on the columns j > q for all C in the complement. On the columns j ≤ q this holds automatically in K^0. On K_{M,Q} it holds automatically. So m_k^T C = 0 for all C ∈ K^0, and validity forces m_k = 0. The Y-part is symmetric.
5. So L(K) ≥ L(F_{K^0}) ≥ L(K_{M,Q}) + n(p + q), using Lemma 1.1 for the first step. ∎

Lemma 1.5 (transposition). For square K, L(K^T) = L(K), where K^T := {C^T : C ∈ K}.

Proof. f_{C^T}(X, Y) = ⟨C^T, XY⟩ = ⟨C, Y^T X^T⟩ = f_C(Y^T, X^T). Renaming inputs is free. ∎

Transposition maps moves to moves (rows ↔ columns) and dead rows to dead columns. Every statement below therefore has a transposed form, with the same proof.

## 2. Chains and the floor-chain lemma

Definition. chain(K) is the largest total number of directions dropped by a finite sequence of valid moves P and moves F starting at K. Each move is applied to the destination of the previous one.

By Lemmas 1.1 and 1.4, for every such sequence ending at K′, L(K) ≥ n·(directions dropped) + L(K′). In particular L(K) ≥ n·chain(K).

For a nonzero W ⊆ F_2^{a×c}, let γ(W) be the number of alive column directions: c minus the dimension of {ν : Wν = 0}. Equivalently, γ(W) is the dimension of the span of all rows of all C ∈ W. Define α(W) symmetrically.

Lemma 2.1 (floor-chain lemma, fixed column orientation). For all a, c ≥ 1 and every nonzero subspace W ⊆ F_2^{a×c}, with d := dim W and γ := γ(W),

    chain(W) ≥ γ − 1 + ⌈d/γ⌉.

The transposed form also holds: chain(W) ≥ α − 1 + ⌈d/α⌉ with α := α(W).

Proof. Strong induction on d.
1. Let J := {ν : Wν = 0}. Choose a complement R of J in F_2^c, so dim R = γ. Every nonzero element of R is alive in W and in every subspace whose column kernel is J. Put k := ⌈d/γ⌉.
2. Case k = 1. Then P(0, R) is valid (K^0 = W). Its destination is {C ∈ W : CR = 0} = 0, because C already vanishes on J. So chain(W) ≥ γ = γ − 1 + k.
3. Now let k ≥ 2, so d > γ. Pick a row functional m alive in W. Put W′ := W[⟨m⟩] and u := dim(m^T W), so 1 ≤ u ≤ γ < d and dim W′ = d − u > 0.
4. Let J′ := {ν ∈ R : Cν = 0 for all C ∈ W′}, with b := dim J′. Then γ(W′) = γ − b =: γ′ > 0.
5. Case u ≤ b.
   - P(0, J′) is valid on W and its destination contains W′.
   - Then F to W′. By induction, chain(W′) ≥ γ′ − 1 + ⌈(d − u)/γ′⌉.
   - Since d > (k − 1)γ, we get d − u > (k − 1)γ − b ≥ (k − 1)(γ − b) = (k − 1)γ′, using k − 1 ≥ 1. So ⌈(d − u)/γ′⌉ ≥ k.
   - Total: b + γ′ − 1 + k = γ − 1 + k.
6. Case u > b.
   - Put Z := {C ∈ W : m^T C ν = 0 for all ν ∈ J′}. Then m^T Z = (m^T W) ∩ J′^⊥ has dimension ≥ u − b > 0, so m is alive in Z.
   - Let D := {ν ∈ J′ : Cν = 0 for all C ∈ Z} and write J′ = D ⊕ J″.
   - First play P(0, D), skipped if D = 0. It is valid on W because D ⊆ J′ ⊆ R. Its destination W_1 contains Z and W′.
   - Then play P(⟨m⟩, J″) on W_1. Its K^0 contains Z, because Z ⊆ W_1 and Z kills m against J′ ⊇ J″. The functional m is alive in Z. Each nonzero ε ∈ J″ lies outside D, hence is alive in Z. So the move is valid. Its destination contains W′.
   - Then F to W′. These moves drop b + 1 directions.
   - Since d − u > (k − 1)γ − γ ≥ (k − 2)γ′, we get ⌈(d − u)/γ′⌉ ≥ k − 1. So chain(W′) ≥ γ′ + k − 2.
   - Total: b + 1 + γ − b + k − 2 = γ − 1 + k.

The transposed form is the same argument with rows and columns exchanged. ∎

Remark (equivalent symmetric form). Put j := αγ − d ≥ 0 (note d ≤ αγ). Applying the lemma in the orientation of c̄ := max(α, γ) gives chain(W) ≥ α + γ − 1 − ⌊j/c̄⌋. This form implies both fixed-orientation forms: for instance ⌈d/γ⌉ = α − ⌊j/γ⌋ ≤ α − ⌊j/c̄⌋, because γ ≤ c̄.

What matters below is that the lemma may be applied in the column orientation even when γ is smaller than the number of alive rows.

## 3. Agreement density

For F: F_2^m → F_2^r, let agr(F) be the largest fraction of inputs on which F agrees with an affine map F_2^m → F_2^r, in all coordinates at once.

Lemma 3.1 (agreement bound). If an XOR–AND circuit with s AND gates computes F, then agr(F) ≥ (3/4)^s. Hence L(F) ≥ log_{4/3}(1/agr(F)) = log(1/agr(F))/λ.

Proof.
1. For bits u, v, the product uv equals exactly three of the four affine functions 0, u, v, u + v + 1. Check the four points (0,0), (1,0), (0,1), (1,1).
2. Independently for each gate g_i = a_i b_i, choose one of the four replacements uniformly. Substitute it, in topological order, with a_i and b_i evaluated in the modified circuit. The result is an affine circuit A.
3. Fix an input x. If the first i − 1 replacements are correct at x, then a_i and b_i are evaluated correctly at x, and the i-th replacement is correct with probability 3/4, independently of the earlier choices. So all s replacements are correct at x with probability (3/4)^s, and then A(x) = F(x).
4. Averaging over x, some choice of replacements agrees with F on at least a (3/4)^s fraction of inputs. ∎

Lemma 3.2 (bilinear agreement). agr(F_K) = Pr_{X,Y}[F_K(X, Y) = 0] = Pr[XY ∈ K^⊥], with X, Y uniform.

Proof.
1. For an affine map A, Pr[F_K = A] = 2^{−k} Σ_{C ∈ K} E[(−1)^{f_C + A_C}], where k = dim K and A_C is the affine function paired with C.
2. Write A_C = ℓ(X) + ℓ′(Y) + c_0. Average over Y first. E[(−1)^{f_C + A_C}] = ±E_X[(−1)^{ℓ(X)} 1{Y ↦ f_C(X, Y) + ℓ′(Y) is constant}].
3. The set of X where the linear form Y ↦ f_C(X, Y) equals ℓ′ is empty or a coset of the subspace where it equals 0. So each term is at most Pr_X[f_C(X, ·) ≡ 0] in absolute value.
4. For A = 0, every term equals that value, which is nonnegative. Hence A = 0 maximizes the sum.
5. Finally F_K = 0 iff ⟨C, XY⟩ = 0 for all C ∈ K, that is, iff XY ∈ K^⊥. ∎

Lemma 3.3 (density identity). Let D_0 := K^⊥ ⊆ F_2^{n×n}. Then

    agr(F_K) = Σ_R Pr[col(X) = R] · 2^{d_R − n·dim R},

where R ranges over subspaces of F_2^n and d_R = dim(D_0 ∩ (R ⊗ F_2^n)).

Proof. Given col(X) = R, the map Y ↦ XY is a linear surjection onto R ⊗ F_2^n. So XY is uniform on R ⊗ F_2^n, and Pr[XY ∈ D_0 | X] = 2^{d_R − n·dim R}. Apply Lemma 3.2. ∎

Lemma 3.4 (Gaussian binomials and rank). For 0 ≤ b ≤ a,

    2^{b(a−b)} ≤ [a; b]_2 ≤ 4 · 2^{b(a−b)}.

For uniform X ∈ F_2^{n×n}, Pr[rank X = s] ≤ 4 · 2^{−(n−s)²}. Given rank X = s, col(X) is uniform among s-dimensional subspaces.

Proof.
1. [a; b]_2 = Π_{i<b} (2^{a−i} − 1)/(2^{b−i} − 1). Each factor lies between 2^{a−b} and 2^{a−b}/(1 − 2^{−(b−i)}).
2. Π_{j≥1} (1 − 2^{−j}) ≥ (1/2)(3/4)(1 − Σ_{j≥3} 2^{−j}) = 9/32 > 1/4.
3. The number of matrices of rank s is at most [n; s]_2 · 2^{ns}, because the columns lie in the column space. So Pr ≤ 4 · 2^{s(n−s) + ns − n²} = 4 · 2^{−(n−s)²}.
4. Uniformity of the column space follows from invariance under GL_n(F_2). ∎

Lemma 3.5 (counting by rank). Let D_0 ⊆ F_2^{n×n} be a subspace and let a_r be the number of its elements of rank r.

(D) For r ≤ s ≤ n: a_r ≤ ([n; r]_2/[s; r]_2) · max_{dim M = s} 2^{d_M} ≤ 4 · 2^{r(n−s)} · max_{dim M = s} 2^{d_M}. Here d_M = dim(D_0 ∩ (M ⊗ F_2^n)). Also a_r ≤ |D_0|.

(E) For T of rank r and uniform X, Y: Pr[XY = T] ≤ 16(n + 1) · 2^{−N + (n−r)²/4}.

Proof of (D).
1. Let R be a uniform s-dimensional subspace. Counting pairs A ⊆ B with dim A = r and dim B = s gives, for a fixed r-dimensional A, Pr[A ⊆ R] = [n−r; s−r]_2/[n; s]_2 = [s; r]_2/[n; r]_2 ≥ 2^{r(s−r)}/(4 · 2^{r(n−r)}) = 2^{−r(n−s)}/4.
2. So E[#{T ∈ D_0 : rank T = r, col T ⊆ R}] = a_r · Pr[col T ⊆ R], and this is at least a_r 2^{−r(n−s)}/4.
3. But for every R this number is at most |D_0 ∩ (R ⊗ F_2^n)| ≤ max 2^{d_M}.

Proof of (E).
1. Condition on q = rank X and use Lemmas 3.3 and 3.4. Pr[XY = T | col X = R] = 2^{−nq} if col T ⊆ R, and 0 otherwise.
2. Pr[col T ⊆ col X | rank X = q] = [q; r]_2/[n; r]_2 ≤ 4 · 2^{−r(n−q)} for q ≥ r.
3. So Pr[XY = T] ≤ Σ_{q=r}^{n} 16 · 2^{−(n−q)² − r(n−q) − nq}. With p := n − q the exponent is −N + p(n − r − p) ≤ −N + (n − r)²/4.
4. There are at most n + 1 terms. ∎

## 4. The descending sequence and its accumulated gain

From here on, a = c = n.

Lemma 4.1 (descending sequence). There is a chain F_2^{n×n} = K_0 ⊃ K_1 ⊃ … ⊃ K_{N−1} with the following properties.
- codim K_i = i.
- Let a_i and b_i be the increases in dimension of the dead row space and of the dead column space from K_i to K_{i+1}. Then

      L(K_i) ≥ max(1, n·max(a_i, b_i)) + L(K_{i+1}).

- For t < N, put G_t := Σ_{i<t} max(1, n·max(a_i, b_i)), and let A_t, B_t be the dimensions of the dead row and column spaces of K_t. Then

      L(MM_n) ≥ G_t + L(K_t),   G_t ≥ t,   G_t ≥ t + n·A_t − 2n,   G_t ≥ t + n·B_t − 2n.

- The chain of transposes K_i^T has the same properties, with the same G_t and with A and B exchanged.

Proof.
1. Choose K_{i+1} by Lemma 1.2 applied to an optimal circuit for F_{K_i}. Then L(K_i) ≥ 1 + L(K_{i+1}).
2. Suppose a_i ≥ b_i and a_i > 0. Let U be a complement, inside the dead row space of K_{i+1}, of the dead row space of K_i, so dim U = a_i. Every nonzero element of U is alive in K_i, so P(U, 0) is valid on K_i.
3. Its destination K_i[U] contains K_{i+1}, because U is dead there. It differs from K_i, because U is alive in K_i. Since K_{i+1} is a hyperplane, K_i[U] = K_{i+1}. Lemma 1.4 gives L(K_i) ≥ n·a_i + L(K_{i+1}). Columns are symmetric.
4. Telescoping gives L(MM_n) ≥ G_t + L(K_t). Each term is at least 1, so G_t ≥ t.
5. Let S be the set of steps with max(a_i, b_i) ≥ 1. Then G_t ≥ (t − |S|) + n·Σ_{i∈S} a_i = t − |S| + n·A_t, because the full space has no dead rows. Also |S| ≤ Σ(a_i + b_i) = A_t + B_t ≤ 2n.
6. For the transposes, use Lemma 1.5: L(K_i^T) = L(K_i). ∎

The two bounds G_t ≥ t + nA_t − 2n and G_t ≥ t + nB_t − 2n are used separately, never added. The one chain of Lemma 4.1 is fixed once and for all. Every later statement about "time t" refers to K_t of this chain.

## 5. Block inequalities under a budget

Standing assumption (budget): L(MM_n) ≤ 2N + σ for a real σ ≥ 0. Put η := σ/n + 3.

Fix t < N, put K := K_t, and fix a space M of row functionals with s := dim M. Define:
- d := d_M and u := n − s − t/n;
- when u > 0, W := K[M], so that dim W = nu + d > 0;
- J := {ν : Wν = 0}, with b := dim J < n;
- Z := {C ∈ K : m^T C ν = 0 for all m ∈ M, ν ∈ J} = K ∩ (M ⊗ J)^⊥;
- M_0 := {m ∈ M : m^T Z = 0}, with v := dim M_0;
- J_0 := {ν ∈ J : Zν = 0}, with j := dim J_0.

Since W ⊆ Z ⊆ K, every dead row of K that lies in M lies in M_0. Every dead column of K lies in J (it is dead in W), and therefore in J_0.

Lemma 5.1 (evaluation count). v(n − b) ≤ d.

Proof. Count the image of the row evaluation on Z, which has kernel W.
- Lower bound: Z is cut out of K by at most sb linear conditions, so the image has dimension at least (ns − d) − sb.
- Upper bound: for C ∈ Z, the map m ↦ m^T C vanishes on M_0 and takes values in J^⊥ (dimension n − b). So the image has dimension at most (s − v)(n − b).
- Comparing, ns − d − sb ≤ (s − v)(n − b), which rearranges to v(n − b) ≤ d. ∎

Lemma 5.1 uses neither the budget nor the chain: it holds for every subspace K ⊆ F_2^{n×n} and every M, with J the column kernel of K[M]. Lemma 10.1 uses it in this form.

Lemma 5.2 (two-step chains). Assume u > 0. Then

    chain(K) ≥ (s + b − v − B_K) + chain(W)    and    chain(K) ≥ (s + b − j − A_K) + chain(W).

Proof. In both chains, Z is the witness for the second move.

First chain.
1. Let J_0′ be a complement of the dead column space of K inside J_0. P(0, J_0′) is valid on K and drops j − B_K directions. Its destination K_1 contains Z (Z kills J_0) and W.
2. Write M = M_0 ⊕ M_1 and J = J_0 ⊕ J_1. On K_1, play P(M_1, J_1). Its K^0 contains Z. Nonzero elements of M_1 are outside M_0, hence alive in Z. Nonzero elements of J_1 are outside J_0, hence alive in Z. So the move is valid. It drops (s − v) + (b − j) directions, and its destination contains W.
3. Then F to W. Total: s + b − v − B_K.

Second chain.
1. Let M_0′ be a complement of (M_0 ∩ dead rows of K) in M_0. P(M_0′, 0) is valid on K and drops at least v − A_K directions. Its destination contains Z and W.
2. Then P(M_1, J_1) as before.
3. Then F to W. Total at least s + b − j − A_K. ∎

Lemma 5.3 (block inequalities). Under the budget, for every M with u > 0:

    (A1)  bu ≤ nη,
    (A2)  d ≤ b(n − u − b) + (n − b)η ≤ n²η/u,
    (B)   d + bu ≤ (n − b)(j + η).

The transposed statements hold for column spaces Q at the same time t, with d′_Q in place of d_M.

Proof.
1. Lemma 2.1, column orientation, applies to W with γ(W) = n − b (J is exactly the column kernel of W). It gives n·chain(W) ≥ n(n − b − 1) + n(nu + d)/(n − b).
2. Combine Lemma 4.1 with chains: L(MM_n) ≥ G_t + n·(directions dropped) + n·chain(W). Also use t + ns = n² − nu.
3. First chain of Lemma 5.2 together with G_t ≥ t + nB_K − 2n: 2N + σ ≥ n² − nu − 3n − nv + n² + n(nu + d)/(n − b). Hence nu + d ≤ (n − b)(u + v + η), that is, d + bu ≤ (n − b)(v + η). With Lemma 5.1 this gives bu ≤ (n − b)η ≤ nη, which is (A1).
4. Second chain of Lemma 5.2 together with G_t ≥ t + nA_K − 2n gives (B) in the same way.
5. For (A2), play P(M″, 0), where M″ is a complement of M ∩ (dead rows of K) in M. It is valid on K and drops at least s − A_K directions. Its destination is K[M″] = W, because the remaining part of M is dead in K anyway. Then use G_t ≥ t + nA_K − 2n: nu + d ≤ (n − b)(u + b + η), that is, d ≤ b(n − u − b) + (n − b)η.
6. The last bound in (A2) follows from b ≤ nη/u (by (A1)) and 0 ≤ n − u: b(n − u − b) + (n − b)η ≤ b(n − u) + nη ≤ (nη/u)(n − u) + nη = n²η/u.
7. Transposition: apply the same argument to the chain K_i^T (Lemma 4.1). ∎

Lemma 5.4 (projection lemma; budget not used). Let K ⊆ F_2^{a×c} be any subspace. Let M be an s-dimensional space of row functionals, J any space of column functionals, Z := K ∩ (M ⊗ J)^⊥, and J_0 := {ν ∈ J : Zν = 0} with j := dim J_0. Then

    dim(K^⊥ ∩ (F_2^a ⊗ J)) ≥ (a − s)·j + dim(K^⊥ ∩ (M ⊗ J)).

In particular (P★): (n − s)·j ≤ d′_J in the square case.

Proof.
1. Z^⊥ = K^⊥ + M ⊗ J. Each ν ∈ J_0 is killed by Z, so F_2^a ⊗ J_0 ⊆ Z^⊥.
2. Write T ∈ F_2^a ⊗ J_0 as T = D + U with D ∈ K^⊥ and U ∈ M ⊗ J. Then D = T − U ∈ K^⊥ ∩ (F_2^a ⊗ J).
3. Let π be the projection F_2^a ⊗ J → (F_2^a/M) ⊗ J. It kills U, so π(D) = π(T).
4. As T ranges over F_2^a ⊗ J_0, π(T) fills (F_2^a/M) ⊗ J_0, which has dimension (a − s)j. So π(K^⊥ ∩ (F_2^a ⊗ J)) has dimension at least (a − s)j.
5. The kernel of π on K^⊥ ∩ (F_2^a ⊗ J) is K^⊥ ∩ (M ⊗ J). ∎

Caution. These variants are false in general, and counterexamples exist in 2×3 and 3×2: J_0 replaced by J, the right side replaced by d′_{J_0}, and the version without the quotient, n·j ≤ d′_J.

Lemma 5.5 (rank of column evaluation). In the setting of Lemma 5.3, nj ≤ sb + d′_{J_0}.

Proof. The map C ↦ C|_{J_0} on K has rank nj − d′_{J_0}. Its kernel contains Z, and Z has codimension at most sb in K. ∎

## 6. Iterated tables and several times

Normalize. Let e ≥ 0 and assume the budget L(MM_n) ≤ (2 + e)N, so σ = eN and η/n = e + 3/n. Fix a real h ≥ e + 3/n. For a time τ′ ∈ [0, 1) with t′ := ⌊τ′N⌋ < N, put U(z) := 1 − τ′ − z and B_1(z) := min(1, h/U(z)) when U(z) > 0.

Definition (tables). Let Z_grid ⊂ [0, 1] be a finite set. Define A_0 on Z_grid by:
- if U(z) ≤ 0: A_0(z) := min(τ′, z);
- if U(z) > 0: A_0(z) := min(τ′, z, B_1(z), h + max_{0≤w≤B_1(z)} w(1 − U(z) − h − w)).

For each z with U(z) > 0, fix finitely many intervals [l_k, r_k] with 0 ≤ l_k < r_k ≤ 1 and r_k ∈ Z_grid that cover [0, B_1(z)]. Put

    A_{i+1}(z) := min(A_i(z), max_k [(1 − l_k)(h + min(r_k, A_i(r_k)/(1 − z))) − l_k·U(z)]),

and A_{i+1}(z) := A_i(z) when U(z) ≤ 0. Any upper bounds of these quantities may be used instead.

Lemma 6.1 (tables are valid). Under the budget, for every i ≥ 0 and z ∈ Z_grid:
- every row space M of dimension ≤ zn satisfies d_M(t′) ≤ N·A_i(z);
- every column space Q of dimension ≤ zn satisfies d′_Q(t′) ≤ N·A_i(z).

Proof. Induction on i, for rows and columns simultaneously. Put s := dim M, β := b/n, D := d_M/N. Note u/n ≥ U(z), because t′ ≤ τ′N and s ≤ zn.

i = 0.
1. d_M ≤ dim K^⊥ = t′ ≤ τ′N and d_M ≤ ns ≤ zN.
2. If U(z) > 0, then u > 0. By (A1), β ≤ h/U, and β ≤ 1, so β ≤ B_1.
3. By (A2), D ≤ η/u ≤ h/U. Also D ≤ z ≤ 1, so D ≤ B_1 is valid.
4. By (A2) again, D ≤ β(1 − u/n − β) + (1 − β)η/n ≤ h + β(1 − U − h − β), which is at most the quadratic maximum over w ∈ [0, B_1].

i → i + 1. Assume U(z) > 0.
1. Choose k with l_k ≤ β ≤ r_k. Then dim J = b ≤ r_k n.
2. The column form of the hypothesis at r_k gives d′_J ≤ N·A_i(r_k).
3. By (P★), (n − s)j ≤ d′_J, so j/n ≤ A_i(r_k)/(1 − z). Note that z < 1 because U > 0. Also j ≤ b ≤ r_k n.
4. By (B), D ≤ (1 − β)(j/n + η/n) − β·u/n ≤ (1 − l_k)(h + min(r_k, A_i(r_k)/(1 − z))) − l_k U(z).

Columns are symmetric. ∎

The table value A_i(r_k) is read at the right endpoint r_k of the interval: that is what the proof uses. The tables are not claimed to be monotone in z.

Lemma 6.2 (several times). For one chain and one fixed M, d_M(t) ≤ d_M(t′) + max(0, t − t′) for all t, t′ < N. The same holds for d′_Q.

Proof. K_{i+1}^⊥ ⊃ K_i^⊥ with dimension larger by exactly one. So dim(K_i^⊥ ∩ V) is nondecreasing in i and grows by at most 1 per step. ∎

Consequently, let tables be computed at times τ_1, …, τ_m and at the final time τ, all using the same chain. Then for t = ⌊τN⌋ and every row space M with dim M ≤ zn,

    d_M(t)/N ≤ D(z) := min(A^{(τ)}(z), min_v [A^{(τ_v)}(z) + max(0, τ − τ_v) + 1/N]),

because (t − t_v)/N ≤ τ − τ_v + 1/N.

## 7. From the tables to the agreement

Lemma 7.1 (terminal bound). Under the budget, with n ≥ n_0 ≥ 14, let t = ⌊τN⌋ with τ ∈ (0, 1), and let D(z) be valid on a grid as in Section 6 (that is, d_M(t)/N ≤ D(z) for every grid point z and every row space M with dim M ≤ zn). Let H be any upper bound, over all x ∈ [0, 1], of

    (1 − x)²/4 + min(τ, min{ D(z) + x(1 − z + 1/n_0) : z in the grid, z ≥ x + 1/n_0 }).

Then

    L(MM_n)/N ≥ τ − 1/N + (1 − H − 1/n)/λ.

Proof.
1. Let D_0 := K_t^⊥ and a_r := #{T ∈ D_0 : rank T = r}. Put x := r/n.
2. Bound a_r. For a grid point z ≥ x + 1/n_0, put s := ⌊zn⌋. Then s ≥ zn − 1 and zn ≥ r + n/n_0 ≥ r + 1, so s ≥ r and r(n − s)/N ≤ x(1 − z + 1/n_0).
3. By Lemma 3.5(D) and the validity of D: a_r ≤ 4 · 2^{N(D(z) + x(1 − z + 1/n_0))}. Also a_r ≤ 2^t ≤ 4 · 2^{τN}.
4. By Lemma 3.5(E): Pr[XY ∈ D_0] ≤ Σ_r a_r · 16(n + 1) · 2^{−N + (n−r)²/4} ≤ 64(n + 1)² · 2^{−(1−H)N}.
5. For n ≥ 14, 64(n + 1)² ≤ 2^n. This holds at n = 14 (14400 ≤ 16384), and ((n + 2)/(n + 1))² < 2.
6. By Lemmas 3.2 and 3.1, L(K_t) ≥ ((1 − H)N − n)/λ. Apply Lemma 4.1 with G_t ≥ t ≥ τN − 1. ∎

## 8. Proof of Theorem 1

Parameters (Certificate C; checked by verify.py):
- e = 1/128 and n_0 = 10^6;
- final time τ = 2593/10000;
- additional times τ_v ∈ {2200, 2240, …, 2560}/10000 (ten values);
- three iterations of the table recursion;
- z-grid of step 1/10000; the cover intervals are consecutive grid intervals [z_m, z_{m+1}] covering [0, B_1(z)];
- x-intervals of length 1/20000;
- fixed point with scale 10^9, every quantity rounded up;
- h := ⌈(e + 3/n_0)·10^9⌉/10^9 ≥ e + 3/n for all n ≥ n_0;
- 1/N and 1/n replaced by their upper bounds ⌈10^9/n_0²⌉/10^9 and ⌈10^9/n_0⌉/10^9;
- λ replaced by λ′ = 41504/100000 ≥ λ, since 3^100000 > 2^158496.

On each x-interval [lo, hi]:
- the term (1 − x)²/4 is bounded by its value at lo;
- the admissible z are those with z ≥ hi + 1/n_0;
- x(1 − z + 1/n_0) is bounded by its value at hi.

So H bounds the expression of Lemma 7.1 for every x in [0, 1], including x = 1.

Proof.
1. Suppose L(MM_n) ≤ (2 + 1/128)N for some n ≥ 10^6.
2. Lemmas 6.1 and 6.2 make the integer tables (divided by 10^9) valid bounds.
3. The computation gives H = 274218433/10^9 and 1 − H − 1/n_0 > 0.
4. Lemma 7.1 then gives L(MM_n)/N ≥ τ − 1/n_0² + (1 − H − 1/n_0)/λ′ = 2 + 1/128 + Δ with Δ = 243559373703/1297000000000000 > 0. This is a contradiction.
5. Every number in the certificate depends only on n_0 and bounds the true quantity for every n ≥ n_0. So the single computation covers all n ≥ 10^6. ∎

Δ is the margin of the contradiction. It is not an amount that may be added to the constant 1/128.

## 9. Proof of Theorem 3

Parameters (Certificate B; checked by verify.py): τ = 113/500, and the ten values z ∈ {440, 490, 523, 555, 600, 640, 670, 690, 705, 708}/1000. The pairs (e, n_0) are (1/1400, 1200), (1/400, 2500), (1/300, 10^4), (1/280, 2·10^4) and (1/270, 2·10^5). Put h := e + 3/n_0, U := 1 − τ − z > 0 and B_1 := min(1, h/U).

1. For each z, the following quantities bound d_M/N for all row spaces M of dimension ≤ zn at time t = ⌊τN⌋:
   - τ;
   - h/U;
   - h + w(1 − U − h − w), with w = max(0, min(B_1, (1 − U − h)/2)) the maximizer;
   - if B_1 < 1 − τ: h + h/(1 − τ − B_1) + max(0, z − U)·B_1.

   The first three are as in Lemma 6.1 (case i = 0).
2. For the last one, let J_0 be as in Lemma 5.3 with j := dim J_0 ≤ b ≤ B_1 n. The transposed (A2) at the column space J_0, whose u′/n is at least 1 − τ − B_1 > 0, gives d′_{J_0}/N ≤ h/(1 − τ − B_1).
3. By Lemma 5.5, j/n ≤ (s/n)β + h/(1 − τ − B_1).
4. By (B), D ≤ (1 − β)(j/n + η/n) − β·u/n ≤ j/n + h − βU ≤ h + h/(1 − τ − B_1) + β(z − U).
5. Each z gives the line x ↦ D(z) + x(1 − z + 1/n_0), valid for x ≤ z − 1/n_0. Together with the constant line τ, valid everywhere, these lines play the role of Lemma 7.1.
6. Between consecutive points of the set {0, 1, line endpoints, pairwise intersections of lines}, the lower envelope is a single line. So the objective (1 − x)²/4 + envelope is convex there, and its supremum is attained at an endpoint.
7. At an endpoint where a line stops being valid, the certificate evaluates both the one-sided values; the larger is the right limit, with the line removed. So the maximum H over this finite set bounds the objective on all of [0, 1].
8. Exact rational arithmetic gives Δ = τ − 1/n_0² + (1 − H − 1/n_0)/λ′ − 2 − e > 0 for each row of the table. The argument of Section 8 then concludes. ∎

## 10. Proof of Theorem 2

Fix n ≥ 400. Put Δ := ⌊n/100⌋, r := Δ + 1 and B_2 := 2N + Δ. Suppose L(MM_n) ≤ B_2. By Lemma 4.1, the fixed chain then satisfies

    i + L(K_i) ≤ B_2 for all i < N   ("the chain is loaded").

For q ≥ 0 put t_q := qn + r and s_0(q) := n − q − r − 1.

Lemma 10.1 (Lemma A). Let n ≥ 2, t = qn + r with 1 ≤ r ≤ n − 1, and let K ⊆ F_2^{n×n} have codimension t. Assume:
- (i) chain(K) ≤ 2n − q − 1;
- (ii) every column functional is alive in K.

Then for every M with W = K[M] ≠ 0, in the notation of Section 5 (J the column kernel of W, b := dim J, Z, M_0, v, J_0),

    b(n − q − s) ≤ r + (n − b)v − d_M ≤ r.

Assume moreover:
- (iii) every row functional is alive in K.

Then for every M with s ≤ s_0 := n − q − r − 1, the space K[M] is nonzero, all its column functionals are alive (b = 0), and d_M ≤ r. The transposed statement also holds.

Proof.
1. Let J_0 := {ν ∈ J : Zν = 0}. Play P(0, J_0); it is valid by (ii) and its destination contains Z.
2. Then play P(M_1, J_1), with M = M_0 ⊕ M_1 and J = J_0 ⊕ J_1. Z witnesses validity and W survives, exactly as in Lemma 5.2.
3. These moves drop b + s − v directions. Lemma 2.1, column orientation with γ(W) = n − b, gives chain(K) ≥ n + s − v − 1 + ⌈dim W/(n − b)⌉.
4. By (i), dim W ≤ (n − b)(n − q − s + v). Insert dim W = n(n − s − q) − r + d_M to get b(n − q − s) + d_M ≤ r + (n − b)v. Lemma 5.1 then gives the displayed bound.
5. Now let s ≤ s_0. Then n − q − s ≥ r + 1 and dim W ≥ n(r + 1) − r > 0. So b(r + 1) ≤ r, hence b = 0.
6. Then Z = K and M_0 = M ∩ (dead rows of K) = 0 by (iii), so v = 0 and d_M ≤ r. ∎

At a time t_q of a loaded chain, n·chain(K_{t_q}) ≤ L(K_{t_q}) ≤ B_2 − t_q = n(2n − q) − 1. Since chain is an integer, this is (i). The choice r = Δ + 1 is made for this step.

Lemma 10.2 (Lemma B, propagation of full support; full support means that every nonzero row and column functional is alive). Assume the chain is loaded and K_{t_q} has all rows and columns alive. Assume also:
- 1 ≤ r ≤ n − 1;
- s_0(q) ≥ 2;
- n − q − 2 ≥ 0;
- min(n − r − 1, n − q − 2r − 2) ≥ r + 1.

Then K_{t_{q+1}} has all rows and columns alive.

Proof. Let K := K_{t_q}, take a nonzero row functional m, and put W_0 := K[⟨m⟩]. By Lemma 10.1, every space of dimension ≤ s_0 satisfies d ≤ r.

(a) Weight of m. u_0 := dim(m^T K) = n − d_⟨m⟩ ≥ n − r.

(b) Row weights in W_0. For ℓ independent of m, the weight of ℓ in W_0 is dim K[⟨m⟩] − dim K[⟨m, ℓ⟩] = n + d_⟨m⟩ − d_⟨m,ℓ⟩ ≥ n − r. This uses s = 2 ≤ s_0.

(c) Column weights in W_0. Every nonzero ν satisfies w := dim(W_0 ν) ≥ s_0.
- Suppose instead w ≤ s_0 − 1. Choose row functionals ℓ_1, …, ℓ_w that restrict to a dual basis on the w-dimensional space W_0 ν. They are independent of m, because m vanishes on W_0 ν.
- M := ⟨m, ℓ_1, …, ℓ_w⟩ then has dimension w + 1 ≤ s_0, and K[M]ν = 0. This contradicts Lemma 10.1.

So in W_0 every row direction outside ⟨m⟩ and every column direction has weight ≥ s_0. Note s_0 ≤ n − r.

Now suppose m is dead at time t_{q+1}; columns are handled by transposition.
1. Put t_mid := (q + 1)n − 1 and u(i) := dim(m^T K_i). This is nonincreasing and drops by at most 1 per step.
2. From t_mid − t_q = n − 1 − r: u_mid ≥ u_0 − (n − 1 − r) ≥ 1. From u(t_{q+1}) = 0 and t_{q+1} − t_mid = r + 1: u_mid ≤ r + 1.
3. Let W_mid := K_{t_mid}[⟨m⟩] ⊆ W_0. Then dim W_0 − dim W_mid = (n − 1 − r) − u_0 + u_mid ≤ r. Let w_mid be the least weight in W_mid of a nonzero column functional or of a row functional outside ⟨m⟩. Since weights drop by at most the codimension, w_mid ≥ s_0 − r = n − q − 2r − 1.
4. Since m is alive in K_{t_mid}, P(⟨m⟩, 0) gives L(K_{t_mid}) ≥ n + L(W_mid).
5. Put k_0 := min(n − u_mid, w_mid − 1). Apply Lemma 1.2 k_0 times from W_mid. This gives L(W_mid) ≥ k_0 + L(W′) for a subspace W′ ⊆ W_mid of codimension k_0. We have dim W′ ≥ dim W_mid − (n − u_mid) = N − t_mid − n = n(n − q − 2) + 1 ≥ 1.
6. Every direction of W′ has weight ≥ w_mid − k_0 ≥ 1, so all n columns are alive: γ(W′) = n. Lemma 2.1 gives chain(W′) ≥ n − 1 + ⌈dim W′/n⌉ ≥ 2n − q − 2.
7. Hence t_mid + L(K_{t_mid}) ≥ (q + 1)n − 1 + n + k_0 + n(2n − q − 2) = 2N − 1 + k_0. Loadedness gives this ≤ 2N + r − 1, so k_0 ≤ r.
8. But k_0 ≥ min(n − r − 1, n − q − 2r − 2) ≥ r + 1. This is a contradiction. ∎

Proof of Theorem 2.
1. Put q_max := ⌊n/4⌋. At time t_0 = r ≤ n − 1 all rows and columns are alive: a dead row m would force m ⊗ F_2^n ⊆ K^⊥, so the codimension would be ≥ n.
2. For n ≥ 400 and 0 ≤ q ≤ q_max we have r ≤ n/100 + 1. Hence:
   - s_0(q) ≥ 3n/4 − n/100 − 2 ≥ 2;
   - n − q − 2 ≥ 0;
   - n − r − 1 ≥ r + 1;
   - n − q − 2r − 2 ≥ (73/100)n − 4 ≥ r + 1.
3. Lemma 10.2 propagates full support from t_0 up to t_{q_max} =: T. Lemma 10.1 at time T gives d_R ≤ r for every R of dimension ≤ s_0 := s_0(q_max).
4. For dim R = s > s_0, choose R_0 ⊂ R of dimension s_0. Then d_R ≤ d_{R_0} + n(s − s_0) ≤ r + n(s − s_0).
5. Let π_s := Pr[rank X = s]. By Lemma 3.3,

       agr(F_{K_T}) ≤ Σ_{s≤s_0} π_s 2^{r−ns} + Σ_{s>s_0} π_s 2^{r−ns_0} ≤ 2^r agr(MM_n) + 2^{r−ns_0}.

   Here agr(MM_n) = Σ_s π_s 2^{−ns}, by Lemma 3.3 with K^⊥ = 0.
6. By Lemma 3.4, π_s 2^{−ns} ≤ 4 · 2^{−(N − ns + s²)} ≤ 4 · 2^{−3N/4}, so agr(MM_n) ≤ 4(n + 1) · 2^{−3N/4}.
7. Also ns_0 ≥ n(3n/4 − r − 1) and 4(n + 1) ≤ 2^{n(r+1)}. So agr(F_{K_T}) ≤ 2^{−3N/4 + n(r+1) + r + 1}, and

       log(1/agr) ≥ 3N/4 − n(n/100 + 2) − n/100 − 2 ≥ (37/50)N − 3n.

8. λ < 5/12 because 2^19 < 3^12. Also T ≥ N/4 − n. By Lemmas 4.1 and 3.1,

       L(MM_n) ≥ T + L(K_T) ≥ N/4 − n + (12/5)((37/50)N − 3n) = (1013/500)N − (41/5)n.

9. This exceeds 2N + n/100 ≥ B_2 exactly when (13/500)n > 821/100, that is, for n ≥ 316. So it holds for n ≥ 400, contradicting L(MM_n) ≤ B_2.
10. Hence L(MM_n) ≥ B_2 + 1. ∎

Remarks.
- The same closed-form chain works for every n ≥ 316: the four conditions of Lemma 10.2 also hold there.
- Evaluating the sum in step 5 exactly with integers, instead of the coarse bound, extends the conclusion to all n ≥ 125.
- With Δ = 0 and q re-optimized, the same derivation gives 2n² + 1 for n = 40, 43, 44, 45 and all n ≥ 47.
- STATEMENTS.md records the check level of these extensions. They are not used here.
- For n ≥ 1,200, Theorem 3 is stronger.

## 11. Scope and limits

1. Only the constant moves; the exponent does not. All results are lower bounds of the form c·n² (or 2n² + O(n)). Nothing here gives a lower bound n^{2+δ}: not on the AND count, and not on the total gate count of general Boolean circuits.
2. The model is fixed throughout:
   - fan-in-2 AND gates over F_2;
   - XOR gates and constants free;
   - exact computation on all 2^{2n²} inputs.

   A circuit over {AND, OR, NOT} with s binary gates gives an XOR–AND circuit with at most s AND gates (OR(x, y) = x + y + xy). So the bounds also bound the number of binary gates of such circuits. They say nothing about circuits that are correct only on some inputs, or with errors.
3. Ranges of n:
   - Theorem 1 states nothing for n < 10^6.
   - Theorem 2 states nothing for n < 400. The closed form also works for 316 ≤ n < 400 (Section 10).
   - For small n the derivations of this note simply do not reach; this does not mean that the bounds are false there. With Δ = 0, the derivation of Section 10 gives 2n² + 1 for n = 40, 43, 44, 45 and all n ≥ 47 (Remarks in Section 10), but not for the other n ≤ 46. No claim is made that any method fails below these thresholds.
   - The bound L(MM_n) ≥ 2n² + 1 for all n ≥ 38 passed checks by both model families, but it rests on a separate derivation and is not proved in this note.
4. Not optimal. The constants and thresholds are not optimal, and no optimality is claimed. A certificate margin (Δ in Sections 8 and 9) is the margin of a contradiction. It is not an amount that may be added to the constant.
5. Hypotheses that must not be dropped:
   - Lemmas 5.3, 6.1 and 6.2 hold only under the budget assumption, and only for the spaces K_t of the one fixed descending chain of Lemma 4.1. They do not hold for arbitrary subspaces of codimension t.
   - The two gains G_t ≥ t + nA_t − 2n and G_t ≥ t + nB_t − 2n are used separately; a two-sided gain n(A + B) is never claimed.
   - Lemma 10.1 needs the chain bound (i), the liveness hypotheses and r ≥ 1. It must not be applied at times t = qn, where r = 0.
   - Lemma 10.2 uses loadedness at all times of the chain, not at a single time.
6. Two reading rules for the tables:
   - The tables A_i(z) are not claimed to be monotone in z. They are read at the right endpoints r_k, exactly as in Lemma 6.1.
   - Lemma 5.4 must be used in the exact form (P★).
7. Small-size computations are sanity checks, not proofs. These include exhaustive checks of the moves and of the floor-chain lemma on frames up to 3×3, and the n = 2 checks. Every general statement rests on the proofs above.
8. Limit of the certificate type (Proposition 11.1). No certificate of the type of Section 8 can certify a budget e ≥ 9479/341503 (< 1/36); this is a statement about the type only, not about L(MM_n).

Proposition 11.1 (limit of the certificate type). Let λ = log(4/3) and C := 1/4 + 3/(4λ). Fix:
- e ≥ 0 and h ≥ e;
- a final time 0 ≤ τ ≤ 1 and finitely many times 0 ≤ τ_v ≤ 1;
- for each time τ′, tables A_i^{(τ′)} as in Section 6, with any number of iterations and any finite covers of [0, B_1(z)] by intervals 0 ≤ l_k < r_k ≤ 1 whenever U(z) > 0;
- nonnegative shifts δ_v ≥ 0.

Put D(z) := min(A^{(τ)}(z), min_v [A^{(τ_v)}(z) + max(0, τ − τ_v) + δ_v]). Note that the final time τ itself carries shift 0. Let H be an upper bound, over x ∈ [0, 1], of

    (1 − x)²/4 + min(τ, inf_{z∈[x,1]} [D(z) + x(1 − z)]),

and put v := τ + (1 − H)/λ. If v > 2 + e, then e < 1 − 2/C < 9479/341503 < 1/36.

The same holds for the finite-n_0 certificates of Section 8, for every n_0 ≥ 1: in those, h ≥ e + 3/n_0, λ′ ≥ λ, admissible z satisfy z ≥ x + 1/n_0, and all rounding is upward. Their left-hand side is still below v, because the bound H ≥ τ at x = 1 involves no 1/N loss: no z is admissible there, and the term min(τ, ·) equals τ.

So no choice of parameters, iterations, times, grids or threshold in this certificate type yields L(MM_n) > (2 + 9479/341503)n², in particular not (2 + 1/36)n².

Proof.
1. Table floor. A_i(z) ≥ min(τ′, z, h) for all i and z.
   - For i = 0: when U(z) ≤ 0, A_0 = min(τ′, z). When U(z) > 0, we have h/U ≥ h (since 0 < U ≤ 1) and the quadratic term is ≥ h (take w = 0).
   - For i → i + 1: some cover interval contains β = 0, so it has l_k = 0. Its term is h + min(r_k, A_i(r_k)/(1 − z)) ≥ h, because A_i ≥ 0 by induction.
2. The times do not help. For τ_v ≤ τ: min(τ_v, z, h) + τ − τ_v ≥ min(τ, z, h). For τ_v > τ: min(τ_v, z, h) ≥ min(τ, z, h). So D(z) ≥ min(z, g) with g := min(h, τ).
3. Envelope.
   - z ↦ min(z, g) + x(1 − z) is concave on [x, 1], so its infimum is attained at z = x or z = 1. At x_g := 1 − √(1 − g) ≤ g, both endpoint values equal g.
   - Hence H ≥ (1 − x_g)²/4 + g = 1/4 + 3g/4.
   - At x = 1: A^{(τ′)}(1) = τ′, because U(1) ≤ 0. So D(1) ≥ τ, and H ≥ τ.
4. Case g = τ ≤ h. v ≤ τ + (3/4)(1 − τ)/λ ≤ 3/(4λ) < 2, using 3/8 < λ < 3/4.
5. Case g = h < τ. v ≤ φ(τ) := τ + (1 − max(τ, 1/4 + 3h/4))/λ.
   - φ increases up to τ* := 1/4 + 3h/4 and decreases after it, because 1 − 1/λ < 0.
   - So v ≤ C − (3/4)(1/λ − 1)h ≤ C − (3/4)(1/λ − 1)e.
   - Then v > 2 + e gives eC < C − 2.
6. Numbers. λ > 41503/100000, because 3^100000 < 2^158497. So C < 341503/166012 and 1 − 2/C < 9479/341503. Finally 9479 · 36 = 341244 < 341503. ∎

This proposition concerns only the type of certificate above: these tables, the linear time shift, this envelope, and the terminal gain G_t ≥ t. It is not an upper bound on L(MM_n). It says nothing about other inequalities: the stronger second term of Lemma 5.4, longer chains of moves, or terminal gains of the form G_t ≥ t + n·max(A, B) − 2n. Within the type, the largest attainable e is not determined: it lies somewhere between 1/128 (Section 8) and 9479/341503. Failed attempts at 1/127 with particular parameters are not a limit statement.

9. Novelty. Novelty and priority are not asserted (see the related-work paragraph in Section 0.3).
10. Field. Everything is over F_2. The circuit lemmas and the counting are specific to F_2 as written.
