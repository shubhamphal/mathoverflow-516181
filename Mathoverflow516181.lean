module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Locally Constructible `3`-Balls Without Interior Vertices Need Not Be Constructible

We answer MathOverflow question 516181 (Sergiu Alexandru Bisceanu, 2026) in the negative, resolving
Remark 3.22 of Benedetti-Ziegler (2011) and refuting Lemma 2 of Hachimori (1999):

* Hochster constructibility forces gauge-cyclicity outside any `3`-edge cycle; one type-(ii) gluing
  preserves single-edge cyclicity.
* `parentBall16` (`f = (16, 77, 110, 48)`, shellable) and `counterexampleBall15`
  (`f = (15, 75, 109, 48)`, locally constructible, no interior vertices, non-constructible), plus
  extensions to all `n ≥ 15` and `d ≥ 3` and positive results for `d ∈ {1, 2}`.
-/

@[expose] public section

namespace Mathoverflow516181

/-- A finite abstract simplicial complex of nonempty faces closed under nonempty subsets. -/
structure FinSimplicialComplex (V : Type*) where
  /-- The finite set of nonempty faces of the complex. -/
  faces : Finset (Finset V)
  /-- Every face of the complex is nonempty. -/
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  /-- Every nonempty subset of a face is again a face. -/
  down_closed : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces

/-- The vertex set of a finite simplicial complex `K`. -/
def vertices {V : Type*} [DecidableEq V] (K : FinSimplicialComplex V) : Finset V :=
  K.faces.biUnion id

/-- A face `s` of `K` is a facet if it is inclusion-maximal in `K.faces`. -/
def IsFacet {V : Type*} (K : FinSimplicialComplex V) (s : Finset V) : Prop :=
  s ∈ K.faces ∧ ∀ t ∈ K.faces, s ⊆ t → s = t

/-- A complex `K` is pure of dimension `d` if it is nonempty and every facet has card `d + 1`. -/
def IsPure {V : Type*} (d : ℕ) (K : FinSimplicialComplex V) : Prop :=
  K.faces.Nonempty ∧ ∀ s, IsFacet K s → s.card = d + 1

/-- The geometric realization `|K| ⊆ (V → ℝ)` of a finite simplicial complex `K`. -/
def geomRealization {V : Type*} (K : FinSimplicialComplex V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∃ s ∈ K.faces, (∀ v, x v ≠ 0 → v ∈ s) ∧ ∑ v ∈ s, x v = 1}

/-- A pure `d`-complex whose geometric realization is homeomorphic to the closed unit `d`-ball. -/
def IsSimplicialBall {V : Type*} (d : ℕ) (K : FinSimplicialComplex V) : Prop :=
  IsPure d K ∧ Nonempty (geomRealization K ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Boundary `(d - 1)`-facets of `K`: `d`-faces contained in a unique `(d + 1)`-face. -/
def boundaryFacets {V : Type*} [DecidableEq V] (d : ℕ)
    (K : FinSimplicialComplex V) : Finset (Finset V) :=
  K.faces.filter fun s => s.card = d ∧ (K.faces.filter fun t => t.card = d + 1 ∧ s ⊆ t).card = 1

/-- The boundary subcomplex `∂K`: downward closure of `boundaryFacets d K` in `K`. -/
def boundary {V : Type*} [DecidableEq V] (d : ℕ)
    (K : FinSimplicialComplex V) : Finset (Finset V) :=
  K.faces.filter fun s => ∃ t ∈ boundaryFacets d K, s ⊆ t

/-- A `d`-complex `K` has no interior vertices if every vertex lies in `boundary d K`. -/
def HasNoInteriorVertices {V : Type*} [DecidableEq V] (d : ℕ)
    (K : FinSimplicialComplex V) : Prop :=
  ∀ v ∈ vertices K, ({v} : Finset V) ∈ boundary d K

/-- Elementary simplicial collapse removing a free face `σ` and its unique proper coface `τ`. -/
def ElemCollapse {V : Type*} [DecidableEq V] (C C' : Finset (Finset V)) : Prop :=
  ∃ σ ∈ C, ∃ τ ∈ C, σ ⊂ τ ∧ τ.card = σ.card + 1 ∧ (∀ ρ ∈ C, σ ⊂ ρ → ρ = τ) ∧
    C' = (C.erase τ).erase σ

/-- A finite sequence of elementary simplicial collapses from `C` to `D`. -/
def CollapsesTo {V : Type*} [DecidableEq V] (C D : Finset (Finset V)) : Prop :=
  Relation.ReflTransGen ElemCollapse C D

/-- Constructible face systems of dimension `d`. -/
inductive IsConstructibleFaces {V : Type*} [DecidableEq V] : ℕ → Finset (Finset V) → Prop
  | simplex {d : ℕ} (s : Finset V) : s.card = d + 1 → IsConstructibleFaces d (s.powerset.erase ∅)
  | union {d : ℕ} {C₁ C₂ : Finset (Finset V)} :
      IsConstructibleFaces (d + 1) C₁ → IsConstructibleFaces (d + 1) C₂ →
      IsConstructibleFaces d (C₁ ∩ C₂) → IsConstructibleFaces (d + 1) (C₁ ∪ C₂)

/-- A finite simplicial complex `K` is `d`-constructible if `K.faces` is `d`-constructible. -/
def IsConstructible {V : Type*} [DecidableEq V] (d : ℕ) (K : FinSimplicialComplex V) : Prop :=
  IsConstructibleFaces d K.faces

/-- Extended Hochster-constructible face systems allowing disjoint unions in dimension `0`. -/
inductive IsHochsterConstructibleFaces {V : Type*} [DecidableEq V] : ℕ → Finset (Finset V) → Prop
  | simplex {d : ℕ} (s : Finset V) :
      s.card = d + 1 → IsHochsterConstructibleFaces d (s.powerset.erase ∅)
  | union_zero {C₁ C₂ : Finset (Finset V)} :
      IsHochsterConstructibleFaces 0 C₁ → IsHochsterConstructibleFaces 0 C₂ →
      Disjoint C₁ C₂ → IsHochsterConstructibleFaces 0 (C₁ ∪ C₂)
  | union_succ {d : ℕ} {C₁ C₂ : Finset (Finset V)} :
      IsHochsterConstructibleFaces (d + 1) C₁ → IsHochsterConstructibleFaces (d + 1) C₂ →
      IsHochsterConstructibleFaces d (C₁ ∩ C₂) → IsHochsterConstructibleFaces (d + 1) (C₁ ∪ C₂)

/-- Extended Hochster constructibility of a finite simplicial complex `K`. -/
def IsHochsterConstructible {V : Type*} [DecidableEq V] (d : ℕ)
    (K : FinSimplicialComplex V) : Prop :=
  IsHochsterConstructibleFaces d K.faces

/-- Pure shellable face systems of dimension `d`, allowing disjoint `0`-unions. -/
inductive IsShellableFaces {V : Type*} [DecidableEq V] : ℕ → Finset (Finset V) → Prop
  | simplex {d : ℕ} (s : Finset V) : s.card = d + 1 → IsShellableFaces d (s.powerset.erase ∅)
  | add_zero {C₁ : Finset (Finset V)} (v : V) :
      IsShellableFaces 0 C₁ → ({v} : Finset V) ∉ C₁ →
      IsShellableFaces 0 (C₁ ∪ ({v} : Finset V).powerset.erase ∅)
  | add_succ {d : ℕ} {C₁ : Finset (Finset V)} (s : Finset V) :
      IsShellableFaces (d + 1) C₁ → s.card = d + 2 →
      IsShellableFaces d (C₁ ∩ (s.powerset.erase ∅)) →
      IsShellableFaces (d + 1) (C₁ ∪ (s.powerset.erase ∅))

/-- A finite simplicial complex `K` is pure `d`-shellable if `K.faces` is `d`-shellable. -/
def IsShellable {V : Type*} [DecidableEq V] (d : ℕ) (K : FinSimplicialComplex V) : Prop :=
  IsShellableFaces d K.faces

/-- Type-(ii) boundary-triangle gluing identifying `r₁ ≠ r₂` across `{a, b, r₁}`, `{a, b, r₂}`. -/
def IsTypeIIGluing {V W : Type*} [DecidableEq V] [DecidableEq W]
    (K' : FinSimplicialComplex V) (K : FinSimplicialComplex W)
    (q : V → W) (a b r₁ r₂ : V) : Prop :=
  a ≠ b ∧ a ≠ r₁ ∧ a ≠ r₂ ∧ b ≠ r₁ ∧ b ≠ r₂ ∧ r₁ ≠ r₂ ∧
  ({a, b, r₁} : Finset V) ∈ boundaryFacets 3 K' ∧ ({a, b, r₂} : Finset V) ∈ boundaryFacets 3 K' ∧
  ({r₁, r₂} : Finset V) ∉ K'.faces ∧
  (∀ v : V, ({v, r₁} : Finset V) ∈ K'.faces → ({v, r₂} : Finset V) ∈ K'.faces → v = a ∨ v = b) ∧
  q r₁ = q r₂ ∧
  (∀ u v : V, q u = q v → u = v ∨ (u = r₁ ∧ v = r₂) ∨ (u = r₂ ∧ v = r₁)) ∧
  K.faces = K'.faces.image (fun s => s.image q)

/-- A flat `G`-connection on a face family `X`. -/
def IsFlatConnection {V G : Type*} [Group G]
    (X : Finset (Finset V)) (ω : Finset V → Finset V → G) : Prop :=
  (∀ σ ∈ X, ω σ σ = 1) ∧ ∀ σ ∈ X, ∀ τ ∈ X, ∀ ρ ∈ X, σ ⊆ τ → τ ⊆ ρ → ω σ τ * ω τ ρ = ω σ ρ

/-- A flat `G`-connection `ω` lies in the subgroup `H ≤ G` under gauge `g` on `X`. -/
def InGauge {V G : Type*} [Group G] (X : Finset (Finset V))
    (ω : Finset V → Finset V → G) (H : Subgroup G) (g : Finset V → G) : Prop :=
  ∀ σ ∈ X, ∀ τ ∈ X, σ ⊆ τ → (g σ)⁻¹ * ω σ τ * g τ ∈ H

/-- A flat `G`-connection `ω` is gauge-trivial on `X` if it can be gauged into `⊥`. -/
def IsGaugeTrivial {V G : Type*} [Group G] (X : Finset (Finset V))
    (ω : Finset V → Finset V → G) : Prop :=
  ∃ g : Finset V → G, InGauge X ω ⊥ g

/-- A flat `G`-connection `ω` is gauge-cyclic on `X` if it can be gauged into a cyclic subgroup. -/
def IsGaugeCyclic {V G : Type*} [Group G] (X : Finset (Finset V))
    (ω : Finset V → Finset V → G) : Prop :=
  ∃ (γ : G) (g : Finset V → G), InGauge X ω (Subgroup.zpowers γ) g

/-- The vertices and edges of a `3`-edge cycle `u - v - w - u`. -/
def triangleCycleFaces {V : Type*} [DecidableEq V] (u v w : V) : Finset (Finset V) :=
  {{u}, {v}, {w}, {u, v}, {v, w}, {w, u}}

/-- Every constructible face system is Hochster-constructible. -/
theorem IsConstructibleFaces.toHochster {V : Type*} [DecidableEq V] {d : ℕ}
    {C : Finset (Finset V)} (h : IsConstructibleFaces d C) : IsHochsterConstructibleFaces d C := by
  induction h with
  | simplex s hs => exact .simplex s hs
  | union _ _ _ ih₁ ih₂ ih₁₂ => exact .union_succ ih₁ ih₂ ih₁₂

/-- Every constructible simplicial complex is Hochster-constructible. -/
theorem IsConstructible.toHochster {V : Type*} [DecidableEq V] {d : ℕ}
    {K : FinSimplicialComplex V} (h : IsConstructible d K) : IsHochsterConstructible d K :=
  IsConstructibleFaces.toHochster h

/-- Every pure shellable face system is Hochster-constructible. -/
theorem IsShellableFaces.toHochster {V : Type*} [DecidableEq V] {d : ℕ}
    {C : Finset (Finset V)} (h : IsShellableFaces d C) : IsHochsterConstructibleFaces d C := by
  induction h with
  | simplex s hs => exact .simplex s hs
  | add_zero v _ hv ih =>
    refine .union_zero ih (.simplex {v} (by simp)) (Finset.disjoint_right.mpr fun t ht => ?_)
    rcases by simpa [Finset.subset_singleton_iff] using ht with ⟨hne, rfl | rfl⟩ <;> simp_all
  | add_succ s _ hs _ ih₁ ih₁₂ => exact .union_succ ih₁ (.simplex s hs) ih₁₂

/-- Every shellable pure `d`-complex is Hochster-constructible. -/
theorem IsShellable.toHochster {V : Type*} [DecidableEq V] {d : ℕ}
    {K : FinSimplicialComplex V} (h : IsShellable d K) : IsHochsterConstructible d K :=
  IsShellableFaces.toHochster h

section F2Homology
open Finset
variable {V : Type*} [DecidableEq V]
private lemma fQ {α} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} :
    a ∈ s.filter p → a ∈ s ∧ p a := mem_filter.mp
private lemma gQ {α} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} :
    a ∈ s ∧ p a → a ∈ s.filter p := mem_filter.mpr
private lemma mQ {α} {p : α → Bool} {a : α} {l : List α} : a ∈ l.filter p → a ∈ l :=
  List.mem_of_mem_filter
private lemma eQ {α} [BEq α] [LawfulBEq α] {a b : α} {l : List α} : a ∈ l.erase b → a ∈ l :=
  List.mem_of_mem_erase
private lemma aQ {α} {p : α → Bool} {l : List α} (h : l.all p = true) : ∀ x ∈ l, p x = true :=
  List.all_eq_true.mp h
private lemma bQ {a b : Bool} : (a && b) = true → a = true ∧ b = true :=
  (Bool.and_eq_true a b).mp
private lemma sQ {α} {a b : Finset α} : a ⊆ b → b ⊆ a → a = b := Subset.antisymm
private lemma xQ {α} {p : α → Prop} {a b : Subtype p} : a.1 = b.1 → a = b := Subtype.ext
private def q0 (C : Finset (Finset V)) (k : ℕ) : Finset (Finset V) :=
  C.filter fun s => s.card = k
private def q3 (d : ℕ) (C : Finset (Finset V)) : Finset (Finset V) :=
  C.filter fun s => s.card = d ∧ (C.filter fun t => t.card = d + 1 ∧ s ⊆ t).card = 1
private def q4 (d : ℕ) (C : Finset (Finset V)) : Finset (Finset V) :=
  C.filter fun s => ∃ t ∈ q3 d C, s ⊆ t
private def y0 (C : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  (C.filter fun s => v ∈ s ∧ 2 ≤ s.card).image fun s => s.erase v
private def y2 (C : Finset (Finset V)) : Prop :=
  (∀ s ∈ C, s.Nonempty) ∧ ∀ s ∈ C, ∀ t ⊆ s, t.Nonempty → t ∈ C
private def w5 (d : ℕ) (C : Finset (Finset V)) : Prop :=
  y2 C ∧ C.Nonempty ∧ (∀ s ∈ C, s.card ≤ d + 1) ∧ ∀ s ∈ C, ∃ t ∈ C, t.card = d + 1 ∧ s ⊆ t
private lemma cu {d : ℕ} (s : Finset V) (hs : #s = d + 1) :
    w5 d (s.powerset.erase ∅) :=
  have hne : s ≠ ∅ := (card_pos.mp (by omega)).ne_empty
  ⟨⟨fun _ h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1, fun _ h _ u n => mem_erase.mpr
      ⟨n.ne_empty, mem_powerset.mpr (u.trans (mem_powerset.mp (mem_erase.mp h).2))⟩⟩,
    ⟨s, by simp [hne]⟩, fun _ h => hs ▸ card_le_card (mem_powerset.mp (mem_erase.mp h).2),
    fun _ h => ⟨s, by simp [hne], hs, mem_powerset.mp (mem_erase.mp h).2⟩⟩
private lemma bb {d : ℕ} {C₁ C₂ : Finset (Finset V)}
    (h₁ : w5 d C₁) (h₂ : w5 d C₂) : w5 d (C₁ ∪ C₂) :=
  ⟨⟨fun s h => (mem_union.mp h).elim (h₁.1.1 s) (h₂.1.1 s), fun s h t r n => (mem_union.mp h).elim
      (mem_union_left _ <| h₁.1.2 s · t r n) (mem_union_right _ <| h₂.1.2 s · t r n)⟩,
    h₁.2.1.mono subset_union_left, fun s h => (mem_union.mp h).elim (h₁.2.2.1 s) (h₂.2.2.1 s),
    fun s h => (mem_union.mp h).elim
      (fun h => let ⟨t, m, c, r⟩ := h₁.2.2.2 s h; ⟨t, mem_union_left _ m, c, r⟩)
      (fun h => let ⟨t, m, c, r⟩ := h₂.2.2.2 s h; ⟨t, mem_union_right _ m, c, r⟩)⟩
private lemma y4 {d : ℕ} {C : Finset (Finset V)}
    (h : IsHochsterConstructibleFaces d C) : w5 d C := by
  induction h with
  | simplex s hs => exact cu s hs
  | union_zero _ _ _ a b | union_succ _ _ _ a b _ => exact bb a b
private lemma y3 {C : Finset (Finset V)} (_ : y2 C) {v : V}
    {t : Finset V} : t ∈ y0 C v ↔ v ∉ t ∧ t.Nonempty ∧ insert v t ∈ C := by
  simp only [y0, mem_image, mem_filter]
  exact ⟨by rintro ⟨s, ⟨h, m, c⟩, rfl⟩; exact ⟨notMem_erase v s,
      card_pos.mp (by rw [card_erase_of_mem m]; omega), by rwa [insert_erase m]⟩,
    fun ⟨m, n, i⟩ => ⟨_, ⟨i, mem_insert_self v t,
      by have := n.card_pos; rw [card_insert_of_notMem m]; omega⟩, erase_insert m⟩⟩
private lemma p7 {C : Finset (Finset V)} (hC : y2 C) {k : ℕ} (hk : 1 ≤ k)
    {v : V} {t : Finset V} (ht : t ∈ q0 C (k + 1)) (hvt : v ∈ t) :
    t.erase v ∈ q0 (y0 C v) k :=
  have hc : #(t.erase v) = k := by rw [card_erase_of_mem hvt, (fQ ht).2]; rfl
  gQ ⟨(y3 hC).mpr ⟨notMem_erase v t, card_pos.mp (hc ▸ hk),
    by rw [insert_erase hvt]; exact (fQ ht).1⟩, hc⟩
private lemma h8 {d : ℕ} {C : Finset (Finset V)} (hp : w5 (d + 1) C)
    {v : V} (hv : ({v} : Finset V) ∈ C) : w5 d (y0 C v) := by
  obtain ⟨t₀, ht₀, c₀, r₀⟩ := hp.2.2.2 {v} hv
  refine ⟨⟨fun _ h => ((y3 hp.1).mp h).2.1, fun _ hs t hts ht =>
      let ⟨vs, _, hi⟩ := (y3 hp.1).mp hs
      (y3 hp.1).mpr ⟨fun h => vs (hts h), ht,
        hp.1.2 _ hi _ (insert_subset_insert v hts) (by simp)⟩⟩,
    ⟨_, (fQ (p7 hp.1 (by omega) (gQ ⟨ht₀, c₀⟩) (by simpa using r₀))).1⟩,
    fun _ hs => let ⟨vs, _, hi⟩ := (y3 hp.1).mp hs
      by have := hp.2.2.1 _ hi; rw [card_insert_of_notMem vs] at this; omega,
    fun s hs => let ⟨vs, _, hi⟩ := (y3 hp.1).mp hs
      let ⟨t, ht, c, r⟩ := hp.2.2.2 _ hi
      let hl := fQ (p7 hp.1 (by omega)
        (gQ ⟨ht, c⟩) (r (mem_insert_self v s)))
      ⟨_, hl.1, hl.2, subset_erase.mpr ⟨(subset_insert v s).trans r, vs⟩⟩⟩
private lemma da {C : Finset (Finset V)} (hC : y2 C) {v : V}
    {s : Finset V} (hvs : v ∉ s) (k : ℕ) (hk : 1 ≤ k) :
    #((y0 C v).filter fun r => #r = k ∧ s ⊆ r) = #(C.filter fun t => #t = k + 1 ∧ insert v s ⊆ t) :=
  card_bij (fun r _ => insert v r)
    (fun _ hr => let ⟨l, k', r⟩ := fQ hr; let ⟨hv, _, hi⟩ := (y3 hC).mp l
      gQ ⟨hi, by rw [card_insert_of_notMem hv, k'], insert_subset_insert v r⟩)
    (fun _ a _ b e => by
      simpa [erase_insert ((y3 hC).mp (fQ a).1).1,
        erase_insert ((y3 hC).mp (fQ b).1).1] using congrArg (·.erase v) e)
    fun _ ht => let ⟨m, c, r⟩ := fQ ht; let hv := r (mem_insert_self v s)
      let hl := fQ (p7 hC hk (gQ ⟨m, c⟩) hv)
      ⟨_, gQ ⟨hl.1, hl.2, subset_erase.mpr ⟨(subset_insert v s).trans r, hvs⟩⟩,
        insert_erase hv⟩
private lemma wy {C : Finset (Finset V)} (hC : y2 C) {d : ℕ}
    (hd : 1 ≤ d) {v : V} {s : Finset V} (hvs : v ∉ s) :
    s ∈ q3 d (y0 C v) ↔ insert v s ∈ q3 (d + 1) C := by
  simp only [q3, mem_filter, y3 hC, da hC hvs (d + 1) (by omega), card_insert_of_notMem hvs]
  exact ⟨fun ⟨⟨_, _, i⟩, c, h⟩ => ⟨i, by omega, h⟩,
    fun ⟨i, c, h⟩ => ⟨⟨hvs, card_pos.mp (by omega), i⟩, by omega, h⟩⟩
private lemma xw {d : ℕ} {C : Finset (Finset V)}
    (h : IsHochsterConstructibleFaces (d + 1) C) {v : V} (hv : ({v} : Finset V) ∈ C) :
    IsHochsterConstructibleFaces d (y0 C v) := by
  suffices ∀ m {C : Finset (Finset V)}, IsHochsterConstructibleFaces m C → ∀ d, m = d + 1 →
      ({v} : Finset V) ∈ C → IsHochsterConstructibleFaces d (y0 C v) from this _ h d rfl hv
  intro m C h; induction h with
  | simplex s hs =>
    rintro d rfl hv; have vs : v ∈ s := by simpa using (mem_erase.mp hv).2
    rw [show y0 (s.powerset.erase ∅) v = (s.erase v).powerset.erase ∅ by
      ext x; rw [y3 (cu s hs).1]
      simp only [mem_powerset, mem_erase, nonempty_iff_ne_empty, ne_eq, insert_ne_empty,
        not_false_eq_true, insert_subset_iff, vs, true_and]
      exact ⟨fun ⟨a, b, c⟩ => ⟨b, subset_erase.mpr ⟨c, a⟩⟩,
        fun ⟨b, h⟩ => ⟨(subset_erase.mp h).2, b, (subset_erase.mp h).1⟩⟩]
    exact .simplex _ (by rw [card_erase_of_mem vs]; omega)
  | union_zero => intro _ h; omega
  | @union_succ d' C₁ C₂ h₁ h₂ h₁₂ ih₁ ih₂ ih₁₂ =>
    intro d hm hv; obtain rfl : d = d' := by omega
    have f₁ := (y4 h₁).1; have f₂ := (y4 h₂).1
    have emp {A} (hA : y2 A) (n : ({v} : Finset V) ∉ A) : y0 A v = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h =>
        n (hA.2 _ ((y3 hA).mp h).2.2 {v} (by simp) (by simp))
    rw [show y0 (C₁ ∪ C₂) v = y0 C₁ v ∪ y0 C₂ v by
      simp [y0, filter_union, image_union]]
    by_cases hv₁ : ({v} : Finset V) ∈ C₁
    · by_cases hv₂ : ({v} : Finset V) ∈ C₂
      · have hp := y4 h₁₂
        have hi : y0 (C₁ ∩ C₂) v = y0 C₁ v ∩ y0 C₂ v := by
          ext x; simp only [mem_inter, y3 hp.1, y3 f₁, y3 f₂]
          exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, a, b, d⟩, fun ⟨⟨a, b, c⟩, _, _, d⟩ => ⟨a, b, c, d⟩⟩
        cases d with
        | zero =>
          refine .union_zero (ih₁ 0 rfl hv₁) (ih₂ 0 rfl hv₂) (disjoint_iff_inter_eq_empty.mpr
            (hi ▸ eq_empty_iff_forall_notMem.mpr fun _ ht => ?_))
          obtain ⟨vt, hn, ins⟩ := (y3 hp.1).mp ht
          have := hp.2.2.1 _ ins; have := hn.card_pos; rw [card_insert_of_notMem vt] at *; omega
        | succ e =>
          exact .union_succ (ih₁ _ rfl hv₁) (ih₂ _ rfl hv₂)
            (hi ▸ ih₁₂ e rfl (mem_inter.mpr ⟨hv₁, hv₂⟩))
      · simpa [emp f₂ hv₂] using ih₁ d rfl hv₁
    · simpa [emp f₁ hv₁] using ih₂ d rfl ((mem_union.mp hv).resolve_left hv₁)
private def q7 (k : ℕ) (α : Finset (Finset V)) : Finset (Finset V) :=
  ((α.biUnion Finset.powerset).filter fun τ => τ.card = k).filter fun τ =>
    Odd ((α.filter fun σ => τ ⊆ σ).card)
private lemma x6 {k : ℕ} {α : Finset (Finset V)} {τ : Finset V} :
    τ ∈ q7 k α ↔ τ.card = k ∧ Odd ((α.filter fun σ => τ ⊆ σ).card) := by
  simp only [q7, mem_filter, mem_biUnion, mem_powerset]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun ⟨c, o⟩ =>
    let ⟨σ, h⟩ := card_pos.mp o.pos; ⟨⟨⟨σ, (fQ h).1, (fQ h).2⟩, c⟩, o⟩⟩
private lemma db (A B : Finset (Finset V)) :
    #(symmDiff A B) + 2 * #(A ∩ B) = #A + #B := by
  rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have := card_sdiff_add_card_inter A B; have := inter_comm B A ▸ card_sdiff_add_card_inter B A
  omega
private lemma w9 (k : ℕ) (α β : Finset (Finset V)) :
    q7 k (symmDiff α β) = symmDiff (q7 k α) (q7 k β) := by
  have hodd (A B : Finset (Finset V)) : Odd #(symmDiff A B) ↔ (Odd #A ↔ ¬ Odd #B) := by
    rw [show Odd #(symmDiff A B) ↔ Odd (#(symmDiff A B) + 2 * #(A ∩ B)) by simp [Nat.odd_add],
      db, Nat.odd_add, Nat.not_odd_iff_even]
  ext τ
  have hf : (symmDiff α β).filter (τ ⊆ ·) = symmDiff (α.filter (τ ⊆ ·)) (β.filter (τ ⊆ ·)) := by
    ext x; simp only [mem_filter, mem_symmDiff]
    exact ⟨fun ⟨h, p⟩ => h.elim (fun ⟨a, b⟩ => .inl ⟨⟨a, p⟩, fun c => b c.1⟩)
        fun ⟨a, b⟩ => .inr ⟨⟨a, p⟩, fun c => b c.1⟩,
      fun h => h.elim (fun ⟨⟨a, p⟩, b⟩ => ⟨.inl ⟨a, fun c => b ⟨c, p⟩⟩, p⟩)
        fun ⟨⟨a, p⟩, b⟩ => ⟨.inr ⟨a, fun c => b ⟨c, p⟩⟩, p⟩⟩
  simp only [mem_symmDiff, x6, hf, hodd]
  by_cases c : #τ = k <;> by_cases p : Odd #({x ∈ α | τ ⊆ x}) <;>
    by_cases q : Odd #({x ∈ β | τ ⊆ x}) <;> simp [c, p, q]
private lemma p9 (k : ℕ) : q7 k (∅ : Finset (Finset V)) = ∅ := by
  ext; simp [x6]
private lemma bg (k : ℕ) (σ : Finset V) :
    q7 k {σ} = σ.powerset.filter (·.card = k) := by
  ext τ; rw [x6, mem_filter, mem_powerset]
  by_cases h : τ ⊆ σ <;> simp [filter_singleton, h, and_comm]
private lemma bh {a b : V} (hab : a ≠ b) :
    q7 1 ({{a, b}} : Finset (Finset V)) = {{a}, {b}} := by
  ext s; rw [bg, mem_filter, mem_powerset, mem_insert, mem_singleton]
  refine ⟨fun ⟨hs, h1⟩ => ?_, by rintro (rfl | rfl) <;> simp⟩
  obtain ⟨z, rfl⟩ := card_eq_one.mp h1; rcases by simpa using hs with rfl | rfl <;> simp
private lemma vq {α : Finset (Finset V)} :
    q7 0 α = ∅ ↔ Even #α := by
  simp only [eq_empty_iff_forall_notMem, x6, not_and, Nat.not_odd_iff_even]
  exact ⟨fun h => by simpa using h ∅ card_empty, fun h _ c => by simp [card_eq_zero.mp c, h]⟩
private lemma c7 {k : ℕ} {C α : Finset (Finset V)} (hC : y2 C) (hk : 1 ≤ k)
    (hα : α ⊆ q0 C (k + 1)) : q7 k α ⊆ q0 C k := fun τ hτ => by
  obtain ⟨c, o⟩ := x6.mp hτ; obtain ⟨σ, h⟩ := card_pos.mp o.pos
  exact gQ ⟨hC.2 σ (fQ (hα (fQ h).1)).1 τ
    (fQ h).2 (card_pos.mp (by omega)), c⟩
private lemma cj {α : Finset (Finset V)} {σ : Finset V} (h : σ ∉ α) :
    insert σ α = symmDiff {σ} α := by ext x; by_cases hx : x = σ <;> simp [mem_symmDiff, hx, h]
private lemma bi (α : Finset (Finset V)) : symmDiff α ∅ = α := by ext; simp [mem_symmDiff]
private lemma o3 {α β γ : Finset (Finset V)} (hα : α ⊆ γ) (hβ : β ⊆ γ) : symmDiff α β ⊆ γ :=
  symmDiff_subset_union.trans (union_subset hα hβ)
private lemma h9 (S : Finset (Finset V)) (v : V) :
    #(S.filter (v ∈ ·)) + #(S.filter (v ∉ ·)) = #S := by
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ a b => b a)]
  congr 1; ext x; by_cases h : v ∈ x <;> simp [h]
private lemma dc {s e : Finset V} {k : ℕ} (hes : e ⊆ s) (he : #e = k) (hs : #s = k + 2) :
    #(s.powerset.filter fun t => #t = k + 1 ∧ e ⊆ t) = 2 := by
  rw [show (s.powerset.filter fun t => #t = k + 1 ∧ e ⊆ t) = (s \ e).image (insert · e) by
    ext t; simp only [mem_filter, mem_powerset, mem_image, mem_sdiff]
    refine ⟨fun ⟨ts, tc, et⟩ => ?_, by rintro ⟨x, ⟨xs, xe⟩, rfl⟩; exact
      ⟨insert_subset_iff.mpr ⟨xs, hes⟩, by rw [card_insert_of_notMem xe, he], subset_insert x e⟩⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp (show #(t \ e) = 1 by rw [card_sdiff_of_subset et]; omega)
    obtain ⟨xt, xe⟩ := mem_sdiff.mp (hx ▸ mem_singleton_self x)
    exact ⟨x, ⟨ts xt, xe⟩, by rw [← singleton_union, ← hx, sdiff_union_of_subset et]⟩,
    card_image_of_injOn fun x hx _ _ h =>
      (mem_insert.mp (h ▸ mem_insert_self x e)).resolve_right (mem_sdiff.mp hx).2,
    card_sdiff_of_subset hes]; omega
private lemma k8 (k : ℕ) {α : Finset (Finset V)}
    (hα : ∀ σ ∈ α, σ.card = k + 2) : q7 k (q7 (k + 1) α) = ∅ := by
  induction α using Finset.induction_on with
  | empty => simp [p9]
  | @insert σ β hσβ ih =>
    rw [cj hσβ, w9, w9, ih fun _ h => hα _ (mem_insert_of_mem h), bi, bg]
    ext ρ; simp only [x6, notMem_empty, iff_false, not_and, Nat.not_odd_iff_even, filter_filter]
    exact fun hc => if h : ρ ⊆ σ then
      (dc h hc (hα σ (mem_insert_self σ β))).symm ▸ even_two
    else by rw [filter_eq_empty_iff.mpr fun _ m h' => h (h'.2.trans (mem_powerset.mp m))]; simp
private lemma ia (v : V) (k : ℕ) {α : Finset (Finset V)} (hα : ∀ σ ∈ α, #σ = k + 1)
    (hbd : q7 k α = ∅) : q7 (k + 1) ((α.filter (v ∉ ·)).image (insert v)) = α := by
  ext τ; rw [x6]; by_cases hτc : #τ = k + 1
  · set S := α.filter (τ.erase v ⊆ ·)
    have hco : #(((α.filter (v ∉ ·)).image (insert v)).filter (τ ⊆ ·)) = #(S.filter (v ∉ ·)) := by
      rw [show ((α.filter (v ∉ ·)).image (insert v)).filter (τ ⊆ ·) =
          (S.filter (v ∉ ·)).image (insert v) by
        ext; simp only [S, mem_filter, mem_image]
        exact ⟨by rintro ⟨⟨σ, ⟨a, b⟩, rfl⟩, d⟩; exact ⟨σ, ⟨⟨a, subset_insert_iff.mp d⟩, b⟩, rfl⟩,
          by rintro ⟨σ, ⟨⟨a, b⟩, c⟩, rfl⟩; exact ⟨⟨σ, ⟨a, c⟩, rfl⟩, subset_insert_iff.mpr b⟩⟩]
      exact card_image_of_injOn fun _ a _ b h => by
        simpa [erase_insert (fQ a).2, erase_insert (fQ b).2] using
          congrArg (·.erase v) h
    have hsing (p : Finset V → Prop) [DecidablePred p] (hp : p τ) (q : ∀ {σ}, σ ∈ S → p σ → σ = τ) :
        #(S.filter p) = if τ ∈ α then 1 else 0 := by
      rw [show S.filter p = if τ ∈ α then {τ} else ∅ by
        ext; simp only [mem_filter]; split_ifs with h
        · simpa using ⟨fun ⟨a, b⟩ => q a b, fun r => r ▸ ⟨gQ ⟨h, erase_subset _ _⟩, hp⟩⟩
        · simpa using fun a b => h (q a b ▸ (fQ a).1)]; split_ifs <;> simp
    simp only [hτc, true_and, hco]; by_cases hv : v ∈ τ
    · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp fun o => notMem_empty _
        (hbd ▸ x6.mpr ⟨by rw [card_erase_of_mem hv]; omega, o⟩)
      rw [← h9 S v, hsing (v ∈ ·) hv fun a b => (eq_of_subset_of_card_le
        (insert_erase hv ▸ insert_subset_iff.mpr ⟨b, (fQ a).2⟩)
        (by rw [hα _ (fQ a).1, hτc])).symm] at hm
      by_cases h : τ ∈ α <;> simp only [h, ↓reduceIte, iff_true, iff_false] at hm ⊢
      · exact ⟨m - 1, by omega⟩
      · exact Nat.not_odd_iff_even.mpr ⟨m, by omega⟩
    · rw [hsing (v ∉ ·) hv fun a _ => (eq_of_subset_of_card_le
        (by simpa [erase_eq_of_notMem hv] using (fQ a).2)
        (by rw [hα _ (fQ a).1, hτc])).symm]; by_cases h : τ ∈ α <;> simp [h]
  · simp only [hτc, false_and, false_iff]; exact fun h => hτc (hα τ h)
private lemma dd {k : ℕ} {C₁ C₂ α : Finset (Finset V)}
    (h₁ : ∀ z ⊆ q0 C₁ (k + 1), q7 k z = ∅ → ∃ β ⊆ q0 C₁ (k + 2), q7 (k + 1) β = z)
    (h₂ : ∀ z ⊆ q0 C₂ (k + 1), q7 k z = ∅ → ∃ β ⊆ q0 C₂ (k + 2), q7 (k + 1) β = z)
    (hα : α ⊆ q0 (C₁ ∪ C₂) (k + 1)) (h0 : q7 k α = ∅)
    (hw : α ∩ C₁ ⊆ q0 C₁ (k + 1) → α \ C₁ ⊆ q0 C₂ (k + 1) → q7 k (α ∩ C₁) = q7 k (α \ C₁) →
      ∃ w ⊆ q0 (C₁ ∩ C₂) (k + 1), q7 k w = q7 k (α ∩ C₁)) :
    ∃ β ⊆ q0 (C₁ ∪ C₂) (k + 2), q7 (k + 1) β = α := by
  set α₁ := α ∩ C₁; set α₂ := α \ C₁
  have hsd : α = symmDiff α₁ α₂ := by
    ext x; by_cases h1 : x ∈ α <;> by_cases h2 : x ∈ C₁ <;> simp [α₁, α₂, mem_symmDiff, h1, h2]
  have r₁ : α₁ ⊆ q0 C₁ (k + 1) := fun _ h =>
    gQ ⟨(mem_inter.mp h).2, (fQ (hα (mem_inter.mp h).1)).2⟩
  have r₂ : α₂ ⊆ q0 C₂ (k + 1) := fun _ h => let f := fQ (hα (mem_sdiff.mp h).1)
    gQ ⟨(mem_union.mp f.1).resolve_left (mem_sdiff.mp h).2, f.2⟩
  have eq : q7 k α₁ = q7 k α₂ := symmDiff_eq_bot.mp (by rw [bot_eq_empty, ← w9, ← hsd, h0])
  obtain ⟨w, rw', bw⟩ := hw r₁ r₂ eq
  obtain ⟨β₁, s₁, b₁⟩ := h₁ (symmDiff α₁ w)
    (o3 r₁ (rw'.trans (filter_subset_filter _ inter_subset_left)))
    (by rw [w9, bw, symmDiff_self, bot_eq_empty])
  obtain ⟨β₂, s₂, b₂⟩ := h₂ (symmDiff α₂ w)
    (o3 r₂ (rw'.trans (filter_subset_filter _ inter_subset_right)))
    (by rw [w9, ← eq, bw, symmDiff_self, bot_eq_empty])
  refine ⟨symmDiff β₁ β₂, o3 (s₁.trans (filter_subset_filter _ subset_union_left))
    (s₂.trans (filter_subset_filter _ subset_union_right)), ?_⟩
  rw [w9, b₁, b₂, hsd]
  ext x; by_cases a : x ∈ α₁ <;> by_cases b : x ∈ α₂ <;> by_cases c : x ∈ w <;>
    simp [mem_symmDiff, a, b, c]
private def ic (d : ℕ) (C : Finset (Finset V)) : Prop :=
  ∀ k < d, ∀ α ⊆ q0 C (k + 1), q7 k α = ∅ → ∃ β ⊆ q0 C (k + 2), q7 (k + 1) β = α
private lemma s9 {d : ℕ} {C : Finset (Finset V)}
    (h : IsHochsterConstructibleFaces d C) : ic d C := by
  induction h with
  | simplex s hs =>
    intro k _ α hα hbd; obtain ⟨v, hv⟩ := card_pos.mp (show 0 < #s by omega)
    refine ⟨_, fun _ hρ => ?_, ia v k (fun _ h => (fQ (hα h)).2) hbd⟩
    obtain ⟨σ, m, rfl⟩ := mem_image.mp hρ; obtain ⟨hC, hc⟩ := fQ (hα (fQ m).1)
    exact gQ ⟨mem_erase.mpr ⟨by simp, mem_powerset.mpr
      (insert_subset_iff.mpr ⟨hv, mem_powerset.mp (mem_erase.mp hC).2⟩)⟩,
      by rw [card_insert_of_notMem (fQ m).2, hc]⟩
  | union_zero => intro _ h; omega
  | @union_succ d C₁ C₂ h₁ h₂ h₁₂ ih₁ ih₂ ih₁₂ =>
    refine fun k hk α hα h0 => dd (ih₁ k hk) (ih₂ k hk) hα h0 fun r₁ r₂ eq => ?_
    cases k with
    | zero =>
      refine if hev : Even #(α ∩ C₁) then
        ⟨∅, empty_subset _, by rw [p9, vq.mpr hev]⟩
      else let hp := y4 h₁₂; let ⟨s₀, hs₀⟩ := hp.2.1
        let ⟨v₀, _⟩ := hp.1.1 s₀ hs₀; ⟨{{v₀}}, singleton_subset_iff.mpr (mem_filter.mpr
          ⟨hp.1.2 s₀ hs₀ {v₀} (by simpa) (by simp), by simp⟩), by
          ext s; by_cases h : s = ∅ <;> simp [h, x6, Nat.not_even_iff_odd.mp hev]⟩
    | succ m =>
      exact ih₁₂ m (by omega) _ (fun _ h =>
        let a := fQ (c7 (y4 h₁).1 (by omega) r₁ h)
        let b := fQ (c7 (y4 h₂).1 (by omega) r₂ (eq ▸ h))
        gQ ⟨mem_inter.mpr ⟨a.1, b.1⟩, a.2⟩)
        (k8 m fun _ h => (fQ (r₁ h)).2)
private def g6 (d : ℕ) (F : Finset (Finset V)) (t₁ t₂ : Finset V) : Prop :=
  t₁.card = d + 1 ∧ t₂.card = d + 1 ∧ (t₁ ∩ t₂).card = d ∧ (t₁ ∩ t₂) ∉ F
private def k0 (d : ℕ) (T F : Finset (Finset V)) : Prop :=
  ∀ t₁ ∈ T, ∀ t₂ ∈ T, Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ g6 d F a b) t₁ t₂
private abbrev aw (d : ℕ) (T F : Finset (Finset V)) : Finset V → Finset V → Prop :=
  Relation.ReflTransGen fun a b => a ∈ T ∧ b ∈ T ∧ g6 d F a b
private lemma rj {d : ℕ} {T K : Finset (Finset V)} {x y : Finset V}
    (h : Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ g6 d K a b) x y) :
    Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ g6 d K a b) y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1,
      by simpa [inter_comm] using h.2.2.2.2.1, by simpa [inter_comm] using h.2.2.2.2.2⟩ ih
private lemma de {d : ℕ} {T F : Finset (Finset V)} (hT : ∀ t ∈ T, #t = d + 1)
    {a b r : Finset V} (ha : a ∈ T) (hb : b ∈ T) (hr : #r = d) (hra : r ⊆ a) (hrb : r ⊆ b)
    (hrF : r ∉ F) : aw d T F a b :=
  if hab : a = b then hab ▸ .refl else
    have e : a ∩ b = r := (eq_of_subset_of_card_le (subset_inter hra hrb) (by_contra fun h => hab
      ((eq_of_subset_of_card_le inter_subset_left (by rw [hT a ha]; omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by rw [hT b hb]; omega))))).symm
    .single ⟨ha, hb, hT a ha, hT b hb, e ▸ hr, e ▸ hrF⟩
private lemma df {d : ℕ} {C₁ C₂ : Finset (Finset V)}
    (hc₁ : k0 d (q0 C₁ (d + 1)) ∅)
    (hc₂ : k0 d (q0 C₂ (d + 1)) ∅)
    {a₁ a₂ r : Finset V} (ha₁ : a₁ ∈ q0 C₁ (d + 1)) (ha₂ : a₂ ∈ q0 C₂ (d + 1))
    (hr : #r = d) (hr₁ : r ⊆ a₁) (hr₂ : r ⊆ a₂) :
    k0 d (q0 (C₁ ∪ C₂) (d + 1)) ∅ := fun t₁ ht₁ t₂ ht₂ => by
  set U := q0 (C₁ ∪ C₂) (d + 1)
  have ag {A} (hc : k0 d (q0 A (d + 1)) ∅) (hA : A ⊆ C₁ ∪ C₂) {x y}
      (hx : x ∈ q0 A (d + 1)) (hy : y ∈ q0 A (d + 1)) : aw d U ∅ x y :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨filter_subset_filter _ hA h.1,
      filter_subset_filter _ hA h.2.1, h.2.2⟩) _ _ (hc x hx y hy)
  have to₁ {x} (hx : x ∈ U) : aw d U ∅ x a₁ := (mem_union.mp (fQ hx).1).elim
    (fun m => ag hc₁ subset_union_left (gQ ⟨m, (fQ hx).2⟩) ha₁)
    fun m => (ag hc₂ subset_union_right (gQ ⟨m, (fQ hx).2⟩) ha₂).trans
      (de (fun _ h => (fQ h).2) (filter_subset_filter _ subset_union_right ha₂)
        (filter_subset_filter _ subset_union_left ha₁) hr hr₂ hr₁ (notMem_empty r))
  exact (to₁ ht₁).trans (rj (to₁ ht₂))

omit [DecidableEq V] in
private lemma n7 {d : ℕ} {C : Finset (Finset V)} (hp : w5 d C) :
    (q0 C (d + 1)).Nonempty :=
  let ⟨s, hs⟩ := hp.2.1; let ⟨t, ht, c, _⟩ := hp.2.2.2 s hs; ⟨t, gQ ⟨ht, c⟩⟩
private lemma jk {d : ℕ} {C : Finset (Finset V)} (hd : 1 ≤ d)
    (h : IsHochsterConstructibleFaces d C) : k0 d (q0 C (d + 1)) ∅ := by
  induction h with
  | simplex s hs =>
    have eq {t} (ht : t ∈ q0 (s.powerset.erase ∅) _) : t = s := eq_of_subset_of_card_le
      (mem_powerset.mp (mem_erase.mp (fQ ht).1).2) (by rw [hs, (fQ ht).2])
    exact fun _ a _ b => by rw [eq a, eq b]
  | union_zero => omega
  | union_succ h₁ h₂ h₁₂ ih₁ ih₂ _ =>
    obtain ⟨r, hr⟩ := n7 (y4 h₁₂)
    obtain ⟨r₁, r₂⟩ := mem_inter.mp (fQ hr).1
    obtain ⟨a₁, m₁, c₁, s₁⟩ := (y4 h₁).2.2.2 r r₁
    obtain ⟨a₂, m₂, c₂, s₂⟩ := (y4 h₂).2.2.2 r r₂
    exact df (ih₁ (by omega)) (ih₂ (by omega)) (gQ ⟨m₁, c₁⟩)
      (gQ ⟨m₂, c₂⟩) (fQ hr).2 s₁ s₂
private def qq (L : Finset (Finset V)) : Prop :=
  w5 1 L ∧ k0 1 (q0 L 2) ∅ ∧
    ∀ v : V, ({v} : Finset V) ∈ L → (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 2
private def f5 (S : Finset (Finset V)) : Prop :=
  w5 2 S ∧ k0 2 (q0 S 3) ∅ ∧ (∀ e ∈ q0 S 2, (S.filter fun t => t.card = 3 ∧ e ⊆ t).card = 2) ∧
    (∀ v : V, ({v} : Finset V) ∈ S → qq (y0 S v)) ∧ ∀ z ⊆ q0 S 2, q7 1 z = ∅ →
      ∃ γ ⊆ q0 S 3, q7 2 γ = z
private def w8 (D : Finset (Finset V)) : Prop :=
  w5 2 D ∧ k0 2 (q0 D 3) ∅ ∧ (∀ e ∈ q0 D 2, (D.filter fun t => t.card = 3 ∧ e ⊆ t).card ≤ 2) ∧
    (∀ z ⊆ q0 D 2, q7 1 z = ∅ → ∃ γ ⊆ q0 D 3, q7 2 γ = z) ∧ (∀ γ ⊆ q0 D 3, q7 2 γ = ∅ → γ = ∅) ∧
    qq (q4 2 D)
private def y7 (M : Finset (Finset V)) : Prop :=
  y2 M ∧ (∀ s ∈ q0 M 3, (M.filter fun t => t.card = 4 ∧ s ⊆ t).card ≤ 2) ∧
    (∀ β ⊆ q0 M 4, q7 3 β = ∅ → β = ∅) ∧ ∀ v : V, ({v} : Finset V) ∈ M → (∀ e ∈ q0 (y0 M v) 2,
        ((y0 M v).filter fun t => t.card = 3 ∧ e ⊆ t).card ≤ 2) ∧
      (∀ γ ⊆ q0 (y0 M v) 3, q7 2 γ = ∅ → γ = ∅)
private lemma p5 {M C : Finset (Finset V)} (hM : y7 M)
    (hCfs : y2 C) (hsub : C ⊆ M) : y7 C := by
  have deg {A B : Finset (Finset V)} {k} (h : A ⊆ B)
      (hd : ∀ s ∈ q0 B k, #(B.filter fun t => #t = k + 1 ∧ s ⊆ t) ≤ 2) (s)
      (hs : s ∈ q0 A k) :=
    (card_le_card (filter_subset_filter _ h)).trans (hd s (filter_subset_filter _ h hs))
  have hlk (v) : y0 C v ⊆ y0 M v := image_subset_image (filter_subset_filter _ hsub)
  exact ⟨hCfs, deg hsub hM.2.1, fun β h => hM.2.2.1 β (h.trans (filter_subset_filter _ hsub)),
    fun v hv => ⟨deg (hlk v) (hM.2.2.2 v (hsub hv)).1,
      fun γ h => (hM.2.2.2 v (hsub hv)).2 γ (h.trans (filter_subset_filter _ (hlk v)))⟩⟩
private lemma p8 {d : ℕ} {C β : Finset (Finset V)}
    (hd : ∀ s ∈ q0 C d, (C.filter fun t => t.card = d + 1 ∧ s ⊆ t).card ≤ 2)
    (hC : y2 C) (hd1 : 1 ≤ d) (hβ : β ⊆ q0 C (d + 1)) {s : Finset V} :
    s ∈ q7 d β ↔ s ∈ q0 C d ∧ (β.filter fun t => s ⊆ t).card = 1 := by
  refine ⟨fun hs => ?_, fun ⟨hs, h1⟩ => x6.mpr ⟨(fQ hs).2, h1 ▸ odd_one⟩⟩
  have hsC := c7 hC hd1 hβ hs
  have hle : #(β.filter (s ⊆ ·)) ≤ 2 := (card_le_card fun t ht =>
    let ⟨a, b⟩ := fQ (hβ (fQ ht).1)
    gQ ⟨a, b, (fQ ht).2⟩).trans (hd s hsC)
  obtain ⟨k, hk⟩ := (x6.mp hs).2; exact ⟨hsC, by omega⟩
private lemma j6 {d : ℕ} {C : Finset (Finset V)}
    (hC : y2 C) (hd1 : 1 ≤ d)
    (hd : ∀ s ∈ q0 C d, (C.filter fun t => t.card = d + 1 ∧ s ⊆ t).card ≤ 2) :
    q7 d (q0 C (d + 1)) = q3 d C := by
  ext; rw [p8 hd hC hd1 Subset.rfl]
  simp only [q0, q3, mem_filter, filter_filter, and_assoc]
private lemma vy {d : ℕ} {C : Finset (Finset V)} : q3 d C ⊆ q0 C d :=
  fun _ h => let f := fQ h; gQ ⟨f.1, f.2.1⟩
private lemma cq {d : ℕ} {C K : Finset (Finset V)} (hC : y2 C)
    (hd1 : 1 ≤ d) (hd : ∀ s ∈ q0 C d, #(C.filter fun t => #t = d + 1 ∧ s ⊆ t) ≤ 2)
    {t₀ : Finset V} [DecidablePred (aw d (q0 C (d + 1)) K t₀)] :
    q7 d ((q0 C (d + 1)).filter (aw d (q0 C (d + 1)) K t₀)) ⊆
      q3 d C ∪ (q0 C d ∩ K) := fun e he => by
  obtain ⟨eC, e1⟩ := (p8 hd hC hd1 (filter_subset _ _)).mp he
  refine if h : e ∈ q3 d C then mem_union_left _ h else
    mem_union_right _ (mem_inter.mpr ⟨eC, by_contra fun eK => h ?_⟩)
  obtain ⟨a, ha⟩ := card_eq_one.mp e1
  obtain ⟨ac, ea⟩ := fQ (ha ▸ mem_singleton_self a); obtain ⟨aF, ap⟩ := fQ ac
  refine gQ ⟨(fQ eC).1, (fQ eC).2, (congrArg card ?_).trans e1⟩
  ext t; simp only [mem_filter]; exact ⟨fun ⟨m, c, r⟩ => ⟨⟨gQ ⟨m, c⟩, ap.trans
    (de (fun _ h => (fQ h).2) aF (gQ ⟨m, c⟩)
      (fQ eC).2 ea r eK)⟩, r⟩,
    fun ⟨⟨h, _⟩, r⟩ => ⟨(fQ h).1, (fQ h).2, r⟩⟩
private lemma dh {d : ℕ} {C : Finset (Finset V)}
    (hd : ∀ s ∈ q0 C d, #(C.filter fun t => #t = d + 1 ∧ s ⊆ t) ≤ 2)
    {a b r : Finset V} (ha : a ∈ q0 C (d + 1)) (hb : b ∈ q0 C (d + 1))
    (hab : a ≠ b) (hr : r ∈ q0 C d) (hra : r ⊆ a) (hrb : r ⊆ b) :
    C.filter (fun t => #t = d + 1 ∧ r ⊆ t) = {a, b} ∧ r ∉ q3 d C := by
  have hp : C.filter (fun t => #t = d + 1 ∧ r ⊆ t) = {a, b} := (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨gQ ⟨(fQ ha).1, (fQ ha).2, hra⟩,
      singleton_subset_iff.mpr (gQ ⟨(fQ hb).1, (fQ hb).2, hrb⟩)⟩)
    (card_pair hab ▸ hd r hr)).symm
  exact ⟨hp, fun h => absurd ((fQ h).2.2.symm.trans (hp ▸ card_pair hab)) (by omega)⟩
private lemma bj {d : ℕ} {C γ : Finset (Finset V)}
    (hd : ∀ s ∈ q0 C d, #(C.filter fun t => #t = d + 1 ∧ s ⊆ t) ≤ 2)
    (hγ : γ ⊆ q0 C (d + 1)) {a b r : Finset V} (ha : a ∈ γ)
    (hb : b ∈ q0 C (d + 1)) (hbγ : b ∉ γ) (hr : r ∈ q0 C d)
    (hra : r ⊆ a) (hrb : r ⊆ b) : γ.filter (r ⊆ ·) = {a} ∧ r ∉ q3 d C :=
  let ⟨hp, hn⟩ := dh hd (hγ ha) hb (fun h => hbγ (h ▸ ha)) hr hra hrb
  ⟨by ext u; simp only [mem_filter, mem_singleton]; exact ⟨fun ⟨hu, s⟩ =>
    let f := fQ (hγ hu)
    (by simpa using hp.subset (gQ ⟨f.1, f.2, s⟩) : u = a ∨ u = b).resolve_right
      fun h => hbγ (h ▸ hu), fun h => h ▸ ⟨ha, hra⟩⟩, hn⟩
private lemma o0 {d : ℕ} {C γ : Finset (Finset V)}
    (hC : y2 C) (hd1 : 1 ≤ d)
    (hd : ∀ s ∈ q0 C d, (C.filter fun t => t.card = d + 1 ∧ s ⊆ t).card ≤ 2)
    (hconn : k0 d (q0 C (d + 1)) ∅)
    (hγ : γ ⊆ q0 C (d + 1)) (hbd : q7 d γ ⊆ q3 d C) :
    γ = ∅ ∨ γ = q0 C (d + 1) :=
  if hne : γ.Nonempty then Or.inr (sQ hγ fun t ht => by
    obtain ⟨t₀, ht₀⟩ := hne; induction hconn t₀ (hγ ht₀) t ht with
    | refl => exact ht₀
    | @tail a b _ hab ih =>
      by_contra hb
      have hr : a ∩ b ∈ q0 C d := gQ ⟨hC.2 a (fQ hab.1).1 _
        inter_subset_left (card_pos.mp (hab.2.2.2.2.1 ▸ hd1)), hab.2.2.2.2.1⟩
      obtain ⟨hf, hn⟩ := bj hd hγ (ih hab.1) hab.2.1 hb hr inter_subset_left inter_subset_right
      exact hn (hbd ((p8 hd hC hd1 hγ).mpr ⟨hr, by simp [hf]⟩)))
  else Or.inl (not_nonempty_iff_eq_empty.mp hne)
private lemma oy {L : Finset (Finset V)}
    (h : ∀ v : V, ({v} : Finset V) ∈ L → #(L.filter fun e => #e = 2 ∧ v ∈ e) = 2) :
    (∀ s ∈ q0 L 1, #(L.filter fun e => #e = 2 ∧ s ⊆ e) ≤ 2) ∧ q3 1 L = ∅ :=
  ⟨fun s hs => let ⟨v, q⟩ := card_eq_one.mp (fQ hs).2
    by simpa [q, singleton_subset_iff] using (h v (q ▸ (fQ hs).1)).le,
   eq_empty_iff_forall_notMem.mpr fun _ hs => let ⟨m, c, k⟩ := fQ hs
    let ⟨v, q⟩ := card_eq_one.mp c; by subst q; simp [singleton_subset_iff, h v m] at k⟩
private lemma ig {L P : Finset (Finset V)} (hL : qq L)
    (hP : w5 1 P) (hPconn : k0 1 (q0 P 2) ∅)
    (hsub : P ⊆ L) (hne : q0 P 2 ≠ q0 L 2) : #(q3 1 P) = 2 := by
  set E := q0 P 2
  have hdP (s) (hs : s ∈ q0 P 1) : #(P.filter fun e => #e = 2 ∧ s ⊆ e) ≤ 2 :=
    (card_le_card (filter_subset_filter _ hsub)).trans
      ((oy hL.2.2).1 s (filter_subset_filter _ hsub hs))
  have hbd := j6 hP.1 le_rfl hdP
  have c2 {e : Finset V} (he : #e = 2) : #(q7 1 {e}) = 2 :=
    let ⟨u, w, h, q⟩ := card_eq_two.mp he; by rw [q, bh h, card_pair (by simp [h])]
  have go (A : Finset (Finset V)) (n : ℕ) (hA : A ⊆ E) (ha : A.Nonempty) (hn : #(E \ A) = n)
      (hle : #(q7 1 A) ≤ 2) : #(q7 1 E) ≤ 2 := by
    induction n generalizing A with
    | zero => rwa [sQ hA (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn))] at hle
    | succ n ih =>
      obtain ⟨a₀, ha₀⟩ := ha; obtain ⟨e₁, m1⟩ := card_pos.mp (show 0 < #(E \ A) by omega)
      have step {q} (hq : aw 1 E ∅ a₀ q) (nq : q ∉ A) : ∃ a ∈ A, ∃ b ∈ E \ A, g6 1 ∅ a b := by
        induction hq with
        | refl => exact (nq ha₀).elim
        | @tail x y _ h ihp =>
          exact if hx : x ∈ A then ⟨x, hx, y, mem_sdiff.mpr ⟨h.2.1, nq⟩, h.2.2⟩ else ihp hx
      obtain ⟨a, aA, b, bEA, ab⟩ := step (hPconn a₀ (hA ha₀) e₁ (mem_sdiff.mp m1).1)
        (mem_sdiff.mp m1).2
      obtain ⟨bE, bA⟩ := mem_sdiff.mp bEA
      refine ih (insert b A) (insert_subset_iff.mpr ⟨bE, hA⟩) ⟨b, by simp⟩
        (by rw [sdiff_insert, card_erase_of_mem bEA]; omega) ?_
      have hf := (bj hdP hA aA bE bA (mem_filter.mpr
        ⟨hP.1.2 a (fQ (hA aA)).1 _ inter_subset_left
          (card_pos.mp (ab.2.2.1 ▸ zero_lt_one)), ab.2.2.1⟩)
        inter_subset_left inter_subset_right).1
      have : 0 < #(q7 1 {b} ∩ q7 1 A) := card_pos.mpr ⟨a ∩ b, mem_inter.mpr
        ⟨bg 1 b ▸ gQ ⟨mem_powerset.mpr inter_subset_right, ab.2.2.1⟩,
         x6.mpr ⟨ab.2.2.1, by simp [hf]⟩⟩⟩
      rw [cj bA, w9]
      have := db (q7 1 {b}) (q7 1 A); have := c2 ab.2.1; omega
  obtain ⟨e₀, he₀⟩ := n7 hP
  have := hbd ▸ go {e₀} _ (singleton_subset_iff.mpr he₀) ⟨e₀, by simp⟩ rfl
    (c2 (fQ he₀).2).le
  obtain ⟨m, hm⟩ := vq.mp (show q7 0 (q3 1 P) = ∅ by
    rw [← hbd]; exact k8 0 fun _ h => (fQ h).2)
  have : 0 < #(q3 1 P) := card_pos.mpr (nonempty_iff_ne_empty.mpr fun h0 => hne
    ((o0 hL.1.1 le_rfl (oy hL.2.2).1 hL.2.1
      (γ := E) (filter_subset_filter _ hsub) (by rw [hbd, h0]; exact empty_subset _)).resolve_left
      (nonempty_iff_ne_empty.mp ⟨e₀, he₀⟩)))
  omega
private lemma di {L : Finset (Finset V)} (hp : w5 1 L)
    (hdeg : ∀ v : V, ({v} : Finset V) ∈ L → #(L.filter fun e => #e = 2 ∧ v ∈ e) = 2)
    (honly : ∀ w ⊆ q0 L 2, w.Nonempty → q7 1 w = ∅ → w = q0 L 2) :
    qq L :=
  ⟨hp, fun e₁ h₁ e₂ h₂ => by
    classical
    obtain ⟨d, h0⟩ := oy hdeg
    have hall := honly _ (filter_subset _ _) ⟨e₁, gQ ⟨h₁, Relation.ReflTransGen.refl⟩⟩
      (subset_empty.mp (by simpa [h0] using cq (K := ∅) (t₀ := e₁) hp.1 le_rfl d))
    exact (fQ (hall.symm ▸ h₂)).2, hdeg⟩
private def q9 (T : Finset (Finset V)) : Finset (Finset V) :=
  T.biUnion fun t => t.powerset.erase ∅
private lemma j0 {T : Finset (Finset V)} {s : Finset V} :
    s ∈ q9 T ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t := by
  simp only [q9, mem_biUnion, mem_erase, mem_powerset, ← nonempty_iff_ne_empty]
  exact ⟨fun ⟨t, ht, a, b⟩ => ⟨a, t, ht, b⟩, fun ⟨a, t, ht, b⟩ => ⟨t, ht, a, b⟩⟩
private lemma dk {d : ℕ} {T : Finset (Finset V)} (hne : T.Nonempty)
    (hc : ∀ t ∈ T, #t = d + 1) :
    w5 d (q9 T) ∧ q0 (q9 T) (d + 1) = T := by
  have hm {t} (ht : t ∈ T) : t ∈ q9 T :=
    j0.mpr ⟨card_pos.mp (by rw [hc t ht]; omega), t, ht, Subset.rfl⟩
  refine ⟨⟨⟨fun _ h => (j0.mp h).1, fun _ h _ u n =>
      let ⟨_, t, m, r⟩ := j0.mp h; j0.mpr ⟨n, t, m, u.trans r⟩⟩,
    let ⟨t, m⟩ := hne; ⟨t, hm m⟩, fun _ h => let ⟨_, t, m, r⟩ := j0.mp h; hc t m ▸ card_le_card r,
    fun _ h => let ⟨_, t, m, r⟩ := j0.mp h; ⟨t, hm m, hc t m, r⟩⟩, ?_⟩
  ext s; simp only [q0, mem_filter, j0]
  exact ⟨fun ⟨⟨_, t, m, r⟩, c⟩ => eq_of_subset_of_card_le r (by rw [hc t m, c]) ▸ m,
    fun h => ⟨j0.mp (hm h), hc s h⟩⟩
private lemma uy {d : ℕ} {C : Finset (Finset V)} (hC : y2 C) :
    q4 d C = q9 (q3 d C) := by
  ext s; simp only [q4, mem_filter, j0]
  exact ⟨fun ⟨a, b⟩ => ⟨hC.1 s a, b⟩,
    fun ⟨n, t, m, r⟩ => ⟨hC.2 t (fQ m).1 s r n, t, m, r⟩⟩
private lemma p6 {d : ℕ} {C : Finset (Finset V)} :
    q0 (q4 d C) d = q3 d C := by
  ext s; simp only [q0, q4, mem_filter]
  exact ⟨fun ⟨⟨_, t, m, r⟩, c⟩ => eq_of_subset_of_card_le r (by rw [(fQ m).2.1, c]) ▸ m,
    fun h => ⟨⟨(fQ h).1, s, h, Subset.rfl⟩, (fQ h).2.1⟩⟩
private lemma dq {S : Finset (Finset V)} (hS : f5 S) :
    q7 2 (q0 S 3) = ∅ := by
  rw [j6 hS.1.1 (by omega) fun e h => (hS.2.2.1 e h).le]
  exact eq_empty_iff_forall_notMem.mpr fun e h =>
    absurd ((fQ h).2.2.symm.trans (hS.2.2.1 e (vy h))) (by omega)
private lemma fw {S γ : Finset (Finset V)} (hS : f5 S)
    (hγ : γ ⊆ q0 S 3) (h0 : q7 2 γ = ∅) : γ = ∅ ∨ γ = q0 S 3 :=
  o0 hS.1.1 (by omega) (fun e h => (hS.2.2.1 e h).le) hS.2.1 hγ (by rw [h0]; exact empty_subset _)
private lemma bk {S D : Finset (Finset V)}
    (hS : f5 S) (hD : IsHochsterConstructibleFaces 2 D) (hsub : D ⊆ S)
    (hproper : q0 D 3 ≠ q0 S 3) :
    w8 D ∧
      let D' := q9 (q0 S 3 \ q0 D 3)
      w8 D' ∧ q3 2 D' = q3 2 D ∧ q4 2 D' = q4 2 D ∧ D ∩ D' = q4 2 D ∧ S = D ∪ D' := by
  have hpD := y4 hD; have hconnD := jk (by omega) hD
  have hH1D := s9 hD 1 (by omega)
  have hd_of {X} (hX : X ⊆ S) (e) (he : e ∈ q0 X 2) : #(X.filter fun t => #t = 3 ∧ e ⊆ t) ≤ 2 :=
    (card_le_card (filter_subset_filter _ hX)).trans (hS.2.2.1 e (filter_subset_filter _ hX he)).le
  have hH2D (γ) (hγ : γ ⊆ q0 D 3) (h0 : q7 2 γ = ∅) : γ = ∅ :=
    (fw hS (hγ.trans (filter_subset_filter _ hsub)) h0).resolve_right fun h =>
      hproper (sQ (filter_subset_filter _ hsub) (h ▸ hγ))
  set T' := q0 S 3 \ q0 D 3; set D' := q9 T'
  obtain ⟨hpD', hfc'⟩ := dk (d := 2) (T := T')
    (sdiff_nonempty.mpr fun h => hproper (sQ (filter_subset_filter _ hsub) h))
    fun _ h => (fQ (mem_sdiff.mp h).1).2
  have hD'sub : D' ⊆ S := fun s hs => let ⟨n, t, m, r⟩ := j0.mp hs
    hS.1.1.2 t (fQ (mem_sdiff.mp m).1).1 s r n
  have hbd_D := j6 hpD.1 (by omega) (hd_of hsub)
  have hbd_D' := j6 hpD'.1 (by omega) (hd_of hD'sub)
  have hbd_eq : q3 2 D' = q3 2 D := by
    rw [← hbd_D', ← hbd_D, hfc']; refine (symmDiff_eq_bot.mp ?_).symm
    rw [bot_eq_empty, ← w9, show symmDiff (q0 D 3) T' = q0 S 3 by
      ext t; simp only [T', mem_symmDiff, mem_sdiff]
      exact ⟨fun h => h.elim (fun a => filter_subset_filter _ hsub a.1) fun a => a.1.1,
        fun h => if g : t ∈ q0 D 3 then .inl ⟨g, fun c => c.2 g⟩ else .inr ⟨⟨h, g⟩, g⟩⟩]
    exact dq hS
  have hbdf_eq : q4 2 D' = q4 2 D := by
    rw [uy hpD'.1, uy hpD.1, hbd_eq]
  have hedge_bd {e} (e2 : #e = 2) (eD : e ∈ D) (eD' : e ∈ D') : e ∈ q3 2 D := by
    obtain ⟨t₁, m₁, c₁, r₁⟩ := hpD.2.2.2 e eD; obtain ⟨t₂, m₂, c₂, r₂⟩ := hpD'.2.2.2 e eD'
    have : 0 < #(D.filter fun t => #t = 3 ∧ e ⊆ t) := card_pos.mpr ⟨t₁, gQ ⟨m₁, c₁, r₁⟩⟩
    have hlt : #(D.filter fun t => #t = 3 ∧ e ⊆ t) < #(S.filter fun t => #t = 3 ∧ e ⊆ t) :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset_filter _ hsub, fun q =>
        (mem_sdiff.mp (hfc'.subset (gQ ⟨m₂, c₂⟩))).2 (mem_filter.mpr
          ⟨(fQ (q.symm.subset (gQ ⟨hD'sub m₂, c₂, r₂⟩))).1, c₂⟩)⟩)
    rw [hS.2.2.1 e (gQ ⟨hsub eD, e2⟩)] at hlt
    exact gQ ⟨eD, e2, by change #(D.filter fun t => #t = 3 ∧ e ⊆ t) = 1; omega⟩
  have hne_bd : (q3 2 D).Nonempty := nonempty_iff_ne_empty.mpr fun h =>
    (n7 hpD).ne_empty (hH2D _ Subset.rfl (h ▸ hbd_D))
  have honly' {γ} (hγ : γ ⊆ T') (hγb : q7 2 γ ⊆ q3 2 D) : γ = ∅ ∨ γ = T' := by
    obtain ⟨δ, hδ, hd⟩ := hH1D _ (hγb.trans vy)
      (k8 1 fun _ h => (fQ (mem_sdiff.mp (hγ h)).1).2)
    refine (fw hS (o3 (hγ.trans sdiff_subset) (hδ.trans (filter_subset_filter _ hsub)))
      (by rw [w9, hd, symmDiff_self, bot_eq_empty])).imp
      (fun h0 => eq_empty_iff_forall_notMem.mpr fun _ h =>
        (mem_sdiff.mp (hγ h)).2 (hδ (by rwa [symmDiff_eq_bot.mp h0] at h)))
      fun hall => sQ hγ fun _ h =>
        (mem_symmDiff.mp (hall ▸ (mem_sdiff.mp h).1)).elim And.left
          fun m => ((mem_sdiff.mp h).2 (hδ m.1)).elim
  have hconnD' : k0 2 (q0 D' 3) ∅ := fun t₁ h₁ t₂ h₂ => by
    classical
    have hall := (honly' ((filter_subset _ _).trans hfc'.subset) fun _ h => hbd_eq ▸ by
      simpa using cq (K := ∅) (t₀ := t₁) hpD'.1 (by omega) (hd_of hD'sub) h
      ).resolve_left (nonempty_iff_ne_empty.mp ⟨t₁, gQ ⟨h₁,
        Relation.ReflTransGen.refl⟩⟩)
    exact (fQ (hall ▸ hfc'.subset h₂)).2
  have hH1D' (z) (hz : z ⊆ q0 D' 2) (h0 : q7 1 z = ∅) : ∃ γ ⊆ q0 D' 3, q7 2 γ = z := by
    obtain ⟨γ, hγ, bd⟩ := hS.2.2.2.2 z (hz.trans (filter_subset_filter _ hD'sub)) h0
    set γD := γ ∩ q0 D 3; set γ' := γ \ q0 D 3
    have hsd : γ = symmDiff γD γ' := by
      ext x; by_cases h1 : x ∈ γ <;> by_cases h2 : x ∈ q0 D 3 <;>
        simp [γD, γ', mem_symmDiff, h1, h2]
    have hγ' : γ' ⊆ q0 D' 3 := hfc'.symm ▸ sdiff_subset_sdiff hγ Subset.rfl
    rcases o0 hpD.1 (by omega) (hd_of hsub) hconnD inter_subset_right (fun e he =>
          let ⟨eD, e2⟩ := fQ (c7 hpD.1 (by omega) inter_subset_right he)
          if h : e ∈ D' then hedge_bd e2 eD h else (h (fQ (hz (by
            rw [← bd, hsd, w9]; exact mem_symmDiff.mpr (Or.inl ⟨he, fun h' =>
              h (fQ (c7 hpD'.1 (by omega) hγ' h')).1⟩)))).1).elim) with h | h
    · exact ⟨γ', hγ', by rw [← bd, hsd, show γD = ∅ from h, w9, p9, symmDiff_comm, bi]⟩
    · exact ⟨symmDiff γ' (q0 D' 3), o3 hγ' Subset.rfl, by rw [w9,
        hbd_D', hbd_eq, ← hbd_D, ← h, symmDiff_comm, ← w9, ← hsd, bd]⟩
  have lk_bd {v s} (hs : s ∈ q3 1 (y0 D v)) : insert v s ∈ q3 2 D :=
    (wy hpD.1 le_rfl ((y3 hpD.1).mp (fQ hs).1).1).mp hs
  have hlk2 {v} (vD : ({v} : Finset V) ∈ D) (vD' : ({v} : Finset V) ∈ D') :
      #(q3 1 (y0 D v)) = 2 := by
    obtain ⟨t, m, c, r⟩ := hpD'.2.2.2 {v} vD'; have vt : v ∈ t := by simpa using r
    have ht := mem_sdiff.mp (hfc'.subset (gQ ⟨m, c⟩)); have l := xw hD vD
    refine ig (hS.2.2.2.1 v (hsub vD)) (y4 l)
      (jk le_rfl l) (image_subset_image (filter_subset_filter _ hsub))
      fun q => ht.2 (gQ ⟨?_, c⟩)
    simpa [insert_erase vt] using ((y3 hpD.1).mp
      (fQ (q.symm.subset (p7 hS.1.1 (by omega) ht.1 vt))).1).2.2
  have hcyc : qq (q4 2 D) := by
    obtain ⟨hpB, fcB⟩ := dk (d := 1) hne_bd fun _ h => (fQ h).2.1
    rw [← uy hpD.1] at hpB fcB
    refine di hpB (fun v hv => ?_) fun w hw hne bw => ?_
    · rw [show (q4 2 D).filter (fun e => #e = 2 ∧ v ∈ e) = (q3 1 (y0 D v)).image (insert v) by
        ext e; simp only [mem_filter, mem_image]; exact ⟨fun ⟨eB, e2, ve⟩ =>
          ⟨e.erase v, (wy hpD.1 le_rfl (notMem_erase v e)).mpr
            (by rw [insert_erase ve]; exact fcB.subset (gQ ⟨eB, e2⟩)),
            insert_erase ve⟩, by
          rintro ⟨s, hs, rfl⟩; have b := fQ (lk_bd hs)
          exact ⟨gQ ⟨b.1, _, lk_bd hs, Subset.rfl⟩, b.2.1, mem_insert_self v s⟩⟩,
        card_image_of_injOn fun _ a _ b q => by
          simpa [erase_insert ((y3 hpD.1).mp (fQ a).1).1,
            erase_insert ((y3 hpD.1).mp (fQ b).1).1] using
            congrArg (·.erase v) q]
      exact hlk2 (fQ hv).1 (fQ (hbdf_eq ▸ hv)).1
    · rw [fcB] at hw ⊢
      obtain ⟨γ, hγ, bd⟩ := hH1D' w ((hbd_eq.symm ▸ hw).trans vy) bw
      rw [← bd, (honly' (hγ.trans hfc'.subset) (bd ▸ hw)).resolve_left
        (fun h => hne.ne_empty (by simp [← bd, h, p9])), ← hfc', hbd_D', hbd_eq]
  refine ⟨⟨hpD, hconnD, hd_of hsub, hH1D, hH2D, hcyc⟩,
    ⟨hpD', hconnD', hd_of hD'sub, hH1D', fun γ hγ h0 =>
      (honly' (hγ.trans hfc'.subset) (by simp [h0])).resolve_right fun hall =>
        hne_bd.ne_empty (by rw [← hbd_eq, ← hbd_D', hfc', ← hall, h0]), hbdf_eq ▸ hcyc⟩,
    hbd_eq, hbdf_eq, sQ (fun s hs => ?_) (fun _ h =>
      mem_inter.mpr ⟨(fQ h).1, (fQ (hbdf_eq ▸ h)).1⟩),
    sQ (fun s hs => let ⟨t, m, c, r⟩ := hS.1.2.2.2 s hs; let n := hS.1.1.1 s hs
      if h : t ∈ q0 D 3 then mem_union_left _ (hpD.1.2 t (fQ h).1 s r n)
      else mem_union_right _ (j0.mpr ⟨n, t, mem_sdiff.mpr ⟨gQ ⟨m, c⟩, h⟩, r⟩))
      (union_subset hsub hD'sub)⟩
  obtain ⟨sD, sD'⟩ := mem_inter.mp hs
  have : #s < 3 := by_contra fun h => by
    have c : #s = 3 := by have := hpD.2.2.1 s sD; omega
    exact (mem_sdiff.mp (hfc'.subset (gQ ⟨sD', c⟩))).2 (gQ ⟨sD, c⟩)
  by_cases s2 : #s = 2
  · exact gQ ⟨sD, s, hedge_bd s2 sD sD', Subset.rfl⟩
  · obtain ⟨v, rfl⟩ := card_eq_one.mp (show #s = 1 by have := (hpD.1.1 s sD).card_pos; omega)
    obtain ⟨u, hu⟩ := card_pos.mp ((hlk2 sD sD').symm ▸ zero_lt_two)
    exact gQ ⟨sD, _, lk_bd hu, by simp⟩
private lemma dr {d : ℕ} (hd : 1 ≤ d) {s : Finset V} (hs : #s = d + 2) :
    let S := (s.powerset.erase ∅).erase s
    w5 d S ∧ q0 S (d + 1) = s.powerset.filter (#· = d + 1) ∧ k0 d (q0 S (d + 1)) ∅ ∧
      ∀ e ∈ q0 S d, #(S.filter fun t => #t = d + 1 ∧ e ⊆ t) = 2 := by
  intro S
  have hm {t} : t ∈ S ↔ t.Nonempty ∧ t ⊂ s := by
    simp [S, nonempty_iff_ne_empty, Finset.ssubset_iff_subset_ne, and_comm, and_left_comm]
  have mk {t} (r : t ⊆ s) (c : #t = d + 1) : t ∈ S := hm.mpr ⟨card_pos.mp (by omega),
    Finset.ssubset_iff_subset_ne.mpr ⟨r, fun q => by rw [q, hs] at c; omega⟩⟩
  have hfc : q0 S (d + 1) = s.powerset.filter (#· = d + 1) := by
    ext; simp only [q0, mem_filter, mem_powerset]
    exact ⟨fun ⟨h, c⟩ => ⟨(hm.mp h).2.subset, c⟩, fun ⟨h, c⟩ => ⟨mk h c, c⟩⟩
  obtain ⟨t₀, r₀, c₀⟩ := exists_subset_card_eq (s := s) (n := d + 1) (by omega)
  refine ⟨⟨⟨fun _ h => (hm.mp h).1, fun _ h _ u n =>
      hm.mpr ⟨n, Finset.ssubset_of_subset_of_ssubset u (hm.mp h).2⟩⟩,
    ⟨t₀, mk r₀ c₀⟩, fun _ h => by have := card_lt_card (hm.mp h).2; omega, fun t ht => by
      have r := (hm.mp ht).2; have := card_lt_card r
      obtain ⟨a, ha, ca⟩ := exists_subset_card_eq (s := s \ t) (n := d + 1 - #t)
        (by rw [card_sdiff_of_subset r.subset]; omega)
      have c : #(t ∪ a) = d + 1 := by
        rw [card_union_of_disjoint (disjoint_sdiff.mono_right ha), ca]; omega
      exact ⟨t ∪ a, mk (union_subset r.subset (ha.trans sdiff_subset)) c, c, subset_union_left⟩⟩,
    hfc, fun a ha b hb => if q : a = b then q ▸ .refl else by
      obtain ⟨sa, ca⟩ := fQ (hfc ▸ ha); obtain ⟨sb, cb⟩ := fQ (hfc ▸ hb)
      have := hs ▸ card_le_card (union_subset (mem_powerset.mp sa) (mem_powerset.mp sb))
      have := card_union_add_card_inter a b
      have : #(a ∩ b) < d + 1 := by_contra fun _ => q ((eq_of_subset_of_card_le inter_subset_left
        (by omega)).symm.trans (eq_of_subset_of_card_le inter_subset_right (by omega)))
      exact .single ⟨ha, hb, ca, cb, by omega, notMem_empty _⟩, fun e he => by
      rw [show S.filter (fun t => #t = d + 1 ∧ e ⊆ t) =
          s.powerset.filter (fun t => #t = d + 1 ∧ e ⊆ t) by
        ext; simp only [mem_filter, mem_powerset]
        exact ⟨fun ⟨h, c⟩ => ⟨(hm.mp h).2.subset, c⟩, fun ⟨h, c, r⟩ => ⟨mk h c, c, r⟩⟩]
      exact dc (hm.mp (fQ he).1).2.subset (fQ he).2 hs⟩
private lemma ij {s : Finset V} (hs : #s = 4) :
    f5 (q4 3 (s.powerset.erase ∅)) ∧ ∀ v : V, ({v} : Finset V) ∈ s.powerset.erase ∅ →
        ({v} : Finset V) ∈ q4 3 (s.powerset.erase ∅) := by
  set C := s.powerset.erase ∅
  have hbf : q3 3 C = s.powerset.filter (#· = 3) := by
    ext t; simp only [q3, C, mem_filter, mem_erase, mem_powerset]
    refine ⟨fun ⟨h, c, _⟩ => ⟨h.2, c⟩,
      fun ⟨h, c⟩ => ⟨⟨(card_pos.mp (by omega)).ne_empty, h⟩, c, ?_⟩⟩
    rw [show C.filter (fun u => #u = 4 ∧ t ⊆ u) = {s} by
      ext; simp only [C, mem_filter, mem_erase, mem_powerset, mem_singleton]
      exact ⟨fun ⟨u, k, _⟩ => eq_of_subset_of_card_le u.2 (by omega),
        fun q => by subst q; exact ⟨⟨(card_pos.mp (by omega)).ne_empty, Subset.rfl⟩, hs, h⟩⟩,
      card_singleton]
  obtain ⟨hpS, fc3, hcS, hdS⟩ := dr (d := 2) (by omega) hs
  rw [show q4 3 C = C.erase s by
    ext t; simp only [q4, hbf, mem_filter, mem_erase, mem_powerset]
    exact ⟨fun ⟨h, _, ⟨_, c⟩, r⟩ =>
        ⟨fun q => by have := card_le_card r; rw [q, hs] at this; omega, h⟩,
      fun h => let ⟨u, m, c, r⟩ := hpS.2.2.2 t (mem_erase.mpr h)
        ⟨h.2, u, ⟨mem_powerset.mp (mem_erase.mp (mem_erase.mp m).2).2, c⟩, r⟩⟩]
  refine ⟨⟨hpS, hcS, hdS, fun v hv => ?_, fun z hz h0 => ?_⟩,
    fun v hv => mem_erase.mpr ⟨fun q => by simp [← q] at hs, hv⟩⟩
  · have vs : v ∈ s := by simpa using (mem_erase.mp (mem_erase.mp hv).2).2
    obtain ⟨hpL, _, hcL, hdL⟩ := dr (d := 1) le_rfl
      (s := s.erase v) (by rw [card_erase_of_mem vs, hs])
    rw [show y0 (C.erase s) v = ((s.erase v).powerset.erase ∅).erase (s.erase v) by
      ext t; rw [y3 hpS.1]
      simp only [mem_erase, mem_powerset, nonempty_iff_ne_empty, insert_subset_iff,
        subset_erase, vs, true_and]
      exact ⟨fun ⟨nv, n, ns, _, r⟩ => ⟨fun q => ns (by rw [q, insert_erase vs]), n, r, nv⟩,
        fun ⟨nr, n, r, nv⟩ =>
          ⟨nv, n, fun q => nr (by rw [← q, erase_insert nv]), insert_ne_empty v t, r⟩⟩]
    exact ⟨hpL, hcL, fun u hu => by
      simpa [singleton_subset_iff] using hdL {u} (gQ ⟨hu, card_singleton u⟩)⟩
  · obtain ⟨γ, hγ, hb⟩ := s9 (.simplex s hs) 1 (by omega) z
      (hz.trans (filter_subset_filter _ (erase_subset s C))) h0
    exact ⟨γ, fun _ h => fc3 ▸ mem_filter.mpr
      ⟨(mem_erase.mp (fQ (hγ h)).1).2, (fQ (hγ h)).2⟩, hb⟩
private lemma ik {B W : Finset (Finset V)} (hB : qq B)
    (hW : W ⊆ q0 B 1) (hev : Even #W) : ∃ p ⊆ q0 B 2, q7 1 p = W := by
  let R (u₁ u : V) := ∃ p ⊆ q0 B 2, q7 1 p = symmDiff {{u₁}} {{u}}
  have step {u₁ e a b} (he : e ∈ q0 B 2) (ha : a ∈ e) (hb : b ∈ e)
      (h : R u₁ a) : R u₁ b := if q : a = b then q ▸ h else
    let ⟨p, hp, dp⟩ := h
    ⟨symmDiff p {e}, o3 hp (singleton_subset_iff.mpr he), by
      rw [w9, dp, show e = {a, b} from (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨ha, by simpa⟩) (by rw [(fQ he).2, card_pair q])).symm,
        bh q, cj (by simp [q])]
      ext x; by_cases xu : x = {u₁} <;> by_cases xa : x = {a} <;> by_cases xb : x = {b} <;>
        simp_all [mem_symmDiff]⟩
  obtain ⟨k, hk⟩ := hev; induction k generalizing W with
  | zero => exact ⟨∅, empty_subset _, (card_eq_zero.mp (by omega) : W = ∅) ▸ p9 1⟩
  | succ k ih =>
    obtain ⟨s₁, m₁, s₂, m₂, h12⟩ := one_lt_card.mp (show 1 < #W by omega)
    obtain ⟨u₁, rfl⟩ := card_eq_one.mp (fQ (hW m₁)).2
    obtain ⟨u₂, rfl⟩ := card_eq_one.mp (fQ (hW m₂)).2
    obtain ⟨e₁, f₁, c₁, i₁⟩ := hB.1.2.2.2 _ (fQ (hW m₁)).1
    obtain ⟨e₂, f₂, c₂, i₂⟩ := hB.1.2.2.2 _ (fQ (hW m₂)).1
    have go {q} (hq : aw 1 (q0 B 2) ∅ e₁ q) : ∀ b ∈ q, R u₁ b := by
      induction hq with
      | refl =>
        exact fun _ b => step (gQ ⟨f₁, c₁⟩) (by simpa using i₁) b
          ⟨∅, empty_subset _, by simp [p9]⟩
      | tail _ h ihp =>
        obtain ⟨m, hm⟩ := card_eq_one.mp h.2.2.2.2.1
        obtain ⟨ma, mb⟩ := mem_inter.mp (hm ▸ mem_singleton_self m)
        exact fun _ hb => step h.2.1 mb hb (ihp m ma)
    obtain ⟨p₁, r₁, d₁⟩ := go (hB.2.1 _ (gQ ⟨f₁, c₁⟩) _ (gQ ⟨f₂, c₂⟩))
      u₂ (by simpa using i₂)
    obtain ⟨p₂, r₂, d₂⟩ := ih (((erase_subset _ _).trans (erase_subset _ _)).trans hW)
      (by rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, m₂⟩), card_erase_of_mem m₁]; omega)
    refine ⟨symmDiff p₁ p₂, o3 r₁ r₂, ?_⟩; rw [w9, d₁, d₂]; ext s
    by_cases a : s = {u₁} <;> by_cases b : s = {u₂} <;>
      simp [mem_symmDiff, a, b, m₁, m₂, h12, h12.symm]
private lemma c5 {C : Finset (Finset V)}
    (h : IsHochsterConstructibleFaces 3 C) (hamb : y7 C) :
    f5 (q4 3 C) ∧ ∀ v : V, ({v} : Finset V) ∈ C → ({v} : Finset V) ∈ q4 3 C := by
  have add_cof {k} {A B : Finset (Finset V)} (hdj : Disjoint (q0 A k) (q0 B k))
      (s : Finset V) : #((A ∪ B).filter fun t => #t = k ∧ s ⊆ t) =
        #(A.filter fun t => #t = k ∧ s ⊆ t) + #(B.filter fun t => #t = k ∧ s ⊆ t) := by
    rw [filter_union]; exact card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
      disjoint_left.mp hdj (gQ ⟨(fQ a).1, (fQ a).2.1⟩)
        (gQ ⟨(fQ b).1, (fQ b).2.1⟩))
  have cof_pos {d} {A : Finset (Finset V)} (hA : w5 d A) {s} (hs : s ∈ A) :
      0 < #(A.filter fun t => #t = d + 1 ∧ s ⊆ t) :=
    let ⟨t, m, c, r⟩ := hA.2.2.2 s hs; card_pos.mpr ⟨t, gQ ⟨m, c, r⟩⟩
  suffices ∀ m {C : Finset (Finset V)}, IsHochsterConstructibleFaces m C → m = 3 →
      y7 C → f5 (q4 3 C) ∧
        ∀ v : V, ({v} : Finset V) ∈ C → ({v} : Finset V) ∈ q4 3 C from this 3 h rfl hamb
  intro m C h; induction h with
  | simplex _ hs => rintro rfl _; exact ij hs
  | union_zero => intro; omega
  | @union_succ d C₁ C₂ h₁ h₂ h₁₂ ih₁ ih₂ _ =>
    intro hm hamb; obtain rfl : d = 2 := by omega
    set U := C₁ ∪ C₂; set D := C₁ ∩ C₂
    have hp₁ := y4 h₁; have hp₂ := y4 h₂
    have hp₁₂ := y4 h₁₂; have hpC := bb hp₁ hp₂
    have ha₁ := p5 hamb hp₁.1 subset_union_left
    have ha₂ := p5 hamb hp₂.1 subset_union_right
    obtain ⟨hS₁, hv₁⟩ := ih₁ rfl ha₁; obtain ⟨hS₂, hv₂⟩ := ih₂ rfl ha₂
    have hdj4 : Disjoint (q0 C₁ 4) (q0 C₂ 4) := disjoint_left.mpr fun t a b => by
      have := hp₁₂.2.2.1 t (mem_inter.mpr ⟨(fQ a).1, (fQ b).1⟩)
      have := (fQ a).2; omega
    have hbd_i : q3 3 C₁ ∩ q3 3 C₂ = q0 D 3 := sQ
      (fun _ h => let ⟨a, b⟩ := mem_inter.mp h
        gQ ⟨mem_inter.mpr ⟨(fQ a).1, (fQ b).1⟩,
          (fQ a).2.1⟩) fun s hs => by
        obtain ⟨sD, s3⟩ := fQ hs; obtain ⟨s₁, s₂⟩ := mem_inter.mp sD
        have : 0 < #(C₁.filter fun t => #t = 4 ∧ s ⊆ t) := cof_pos hp₁ s₁
        have : 0 < #(C₂.filter fun t => #t = 4 ∧ s ⊆ t) := cof_pos hp₂ s₂
        have ht : #((C₁ ∪ C₂).filter fun t => #t = 4 ∧ s ⊆ t) ≤ 2 :=
          hamb.2.1 s (gQ ⟨mem_union_left _ s₁, s3⟩)
        rw [add_cof hdj4] at ht; exact mem_inter.mpr
          ⟨gQ ⟨s₁, s3, show #(C₁.filter fun t => #t = 4 ∧ s ⊆ t) = 1 by omega⟩,
           gQ ⟨s₂, s3, show #(C₂.filter fun t => #t = 4 ∧ s ⊆ t) = 1 by omega⟩⟩
    have hDsub {A} (hA : D ⊆ A) (h3 : q0 D 3 ⊆ q3 3 A) : D ⊆ q4 3 A :=
      fun s hs => let ⟨t, m, c, r⟩ := hp₁₂.2.2.2 s hs
        gQ ⟨hA hs, t, h3 (gQ ⟨m, c⟩), r⟩
    have hbd_u : q3 3 U = symmDiff (q3 3 C₁) (q3 3 C₂) := by
      rw [← j6 hpC.1 (by omega) hamb.2.1, ← j6 hp₁.1 (by omega) ha₁.2.1,
        ← j6 hp₂.1 (by omega) ha₂.2.1, ← w9]
      congr 1; rw [show q0 U 4 = q0 C₁ 4 ∪ q0 C₂ 4 by
        simp [U, q0, filter_union], Finset.symmDiff_def, hdj4.sdiff_eq_left,
          hdj4.symm.sdiff_eq_left]
    have hprop {A B} (hA : w5 3 A) (haA : y7 A) (hSB : f5 (q4 3 B)) (hi : q3 3 A ∩ q3 3 B = q0 D 3)
        (hsd : symmDiff (q3 3 A) (q3 3 B) = q3 3 U) :
        q0 D 3 ≠ q0 (q4 3 A) 3 := fun q => by
      rw [p6] at q
      have bA := j6 hA.1 (by omega) haA.2.1
      rcases fw hSB (by rw [p6, ← q, ← hi]; exact inter_subset_right) (show q7 2 (q3 3 A) = ∅ by
          rw [← bA]; exact k8 2 fun _ h => (fQ h).2) with h | h
      · exact (n7 hA).ne_empty (haA.2.2.1 _ Subset.rfl (h ▸ bA))
      · exact (n7 hpC).ne_empty (hamb.2.2.1 _ Subset.rfl
          (by rw [j6 hpC.1 (by omega) hamb.2.1, ← hsd, h.trans p6, symmDiff_self, bot_eq_empty]))
    obtain ⟨hDd, hD₁', bd₁', _, int₁', _⟩ := bk hS₁ h₁₂
      (hDsub inter_subset_left (hbd_i ▸ inter_subset_left)) (hprop hp₁ ha₁ hS₂ hbd_i hbd_u.symm)
    obtain ⟨_, hD₂', bd₂', _, int₂', _⟩ := bk hS₂ h₁₂
      (hDsub inter_subset_right (hbd_i ▸ inter_subset_right))
      (hprop hp₂ ha₂ hS₁ (by rwa [inter_comm]) (by rw [symmDiff_comm, hbd_u]))
    set T₁' := q0 (q4 3 C₁) 3 \ q0 D 3
    set T₂' := q0 (q4 3 C₂) 3 \ q0 D 3
    set D₁' := q9 T₁'; set D₂' := q9 T₂'
    have hbdF : q4 3 U = D₁' ∪ D₂' := (uy hpC.1).trans ((congrArg q9 (show q3 3 U = T₁' ∪ T₂' from
        ext fun x => by
          rw [hbd_u, mem_symmDiff, mem_union, mem_sdiff, mem_sdiff,
            p6 (C := C₁), p6 (C := C₂), ← hbd_i, mem_inter]
          exact ⟨fun h => h.imp (fun a => ⟨a.1, fun c => a.2 c.2⟩) fun b => ⟨b.1, fun c => b.2 c.1⟩,
            fun h => h.imp (fun a => ⟨a.1, fun c => a.2 ⟨a.1, c⟩⟩)
              fun b => ⟨b.1, fun c => b.2 ⟨c, b.1⟩⟩⟩)).trans union_biUnion)
    have subC {A} (hA : y2 A) : q9 (q0 (q4 3 A) 3 \ q0 D 3) ⊆ A := fun _ hx =>
      let ⟨n, t, m, r⟩ := j0.mp hx
      hA.2 t (fQ (fQ (mem_sdiff.mp m).1).1).1 _ r n
    have hint : D₁' ∩ D₂' = q4 2 D := ext fun x => mem_inter.trans
      ⟨fun ⟨a, b⟩ => (Finset.ext_iff.mp int₁' x).mp (mem_inter.mpr
        ⟨mem_inter.mpr ⟨subC hp₁.1 a, subC hp₂.1 b⟩, a⟩),
       fun h => ⟨(mem_inter.mp ((Finset.ext_iff.mp int₁' x).mpr h)).2,
         (mem_inter.mp ((Finset.ext_iff.mp int₂' x).mpr h)).2⟩⟩
    have fcs {A} : q0 (q9 (q0 (q4 3 A) 3 \ q0 D 3)) 3 ⊆ q3 3 A \ q0 D 3 := fun _ hs => by
      obtain ⟨_, t, m, r⟩ := j0.mp (fQ hs).1; rw [p6] at m
      exact eq_of_subset_of_card_le r
        (by rw [(fQ (mem_sdiff.mp m).1).2.1, (fQ hs).2]) ▸ m
    have hpU := bb hD₁'.1 hD₂'.1
    have hdegU (e) (he : e ∈ q0 (D₁' ∪ D₂') 2) :
        #((D₁' ∪ D₂').filter fun t => #t = 3 ∧ e ⊆ t) = 2 := by
      obtain ⟨eU, e2⟩ := fQ he
      have one {A B} (hA : w8 A) (hB : y2 B) (dA : q3 2 A = q3 2 D)
          (dB : q3 2 B = q3 2 D) (eA : e ∈ A) (eB : e ∉ B) :
          #(A.filter fun t => #t = 3 ∧ e ⊆ t) + #(B.filter fun t => #t = 3 ∧ e ⊆ t) = 2 := by
        have : 0 < #(A.filter fun t => #t = 3 ∧ e ⊆ t) := cof_pos hA.1 eA
        have : #(A.filter fun t => #t = 3 ∧ e ⊆ t) ≤ 2 := hA.2.2.1 e (gQ ⟨eA, e2⟩)
        have : #(A.filter fun t => #t = 3 ∧ e ⊆ t) ≠ 1 := fun h1 =>
          eB (fQ (dB.symm.subset (dA.subset (gQ ⟨eA, e2, h1⟩)))).1
        have : #(B.filter fun t => #t = 3 ∧ e ⊆ t) = 0 := card_eq_zero.mpr
          (filter_eq_empty_iff.mpr fun r m h => eB (hB.2 r m e h.2 (card_pos.mp (by omega))))
        omega
      rw [add_cof (disjoint_left.mpr fun _ a b => (mem_sdiff.mp (fcs a)).2
        (hbd_i ▸ mem_inter.mpr ⟨(mem_sdiff.mp (fcs a)).1, (mem_sdiff.mp (fcs b)).1⟩))]
      by_cases e1 : e ∈ D₁'
      · refine if e2' : e ∈ D₂' then ?_ else one hD₁' hD₂'.1.1 bd₁' bd₂' e1 e2'
        have bf := p6.subset (gQ ⟨hint ▸ mem_inter.mpr ⟨e1, e2'⟩, e2⟩)
        rw [(fQ (bd₁'.symm.subset bf)).2.2, (fQ (bd₂'.symm.subset bf)).2.2]
      · rw [add_comm]; exact one hD₂' hD₁'.1.1 bd₂' bd₁' ((mem_union.mp eU).resolve_left e1) e1
    refine ⟨?_, fun v hv => if hvD : ({v} : Finset V) ∈ D then by_contra fun hn => by
        have pl := y4 (xw (.union_succ h₁ h₂ h₁₂) hv)
        refine (n7 pl).ne_empty ((hamb.2.2.2 v hv).2 _ Subset.rfl ?_)
        rw [j6 pl.1 (by omega) (hamb.2.2.2 v hv).1]
        exact eq_empty_iff_forall_notMem.mpr fun _ he => hn (gQ ⟨hv, _,
          (wy hpC.1 (by omega) ((y3 hpC.1).mp (fQ he).1).1).mp he, by simp⟩)
      else by
        have side {A B} (hi : q3 3 A ∩ q3 3 B = q0 D 3) (hu : q3 3 U = symmDiff (q3 3 A) (q3 3 B))
            (h : ({v} : Finset V) ∈ q4 3 A) : ({v} : Finset V) ∈ q4 3 U :=
          let ⟨t, ht, r⟩ := (fQ h).2; gQ ⟨hv, t, hu.symm ▸ mem_symmDiff.mpr
            (Or.inl ⟨ht, fun b => hvD (hp₁₂.1.2 t (mem_filter.mp
              (hi ▸ mem_inter.mpr ⟨ht, b⟩)).1 {v} r (by simp))⟩), r⟩
        exact (mem_union.mp hv).elim (fun m => side hbd_i hbd_u (hv₁ v m))
          fun m => side (by rwa [inter_comm]) (by rwa [symmDiff_comm]) (hv₂ v m)⟩
    obtain ⟨e₀, he₀⟩ := n7 hDd.2.2.2.2.2.1
    obtain ⟨e1, e2⟩ := mem_inter.mp (hint ▸ (fQ he₀).1)
    obtain ⟨a₁, m₁, c₁, r₁⟩ := hD₁'.1.2.2.2 e₀ e1; obtain ⟨a₂, m₂, c₂, r₂⟩ := hD₂'.1.2.2.2 e₀ e2
    rw [hbdF]; refine ⟨hpU, df hD₁'.2.1 hD₂'.2.1 (gQ ⟨m₁, c₁⟩)
      (gQ ⟨m₂, c₂⟩) (fQ he₀).2 r₁ r₂, hdegU, fun v hv => ?_,
      fun z hz h0 => dd hD₁'.2.2.2.1 hD₂'.2.2.2.1 hz h0 fun r₁ r₂ eq => by
        obtain ⟨p, hp, bp⟩ := ik hDd.2.2.2.2.2 (fun _ h =>
          let a := fQ (c7 hD₁'.1.1 le_rfl r₁ h)
          gQ ⟨hint ▸ mem_inter.mpr ⟨a.1,
            (fQ (c7 hD₂'.1.1 le_rfl r₂ (eq ▸ h))).1⟩, a.2⟩)
          (vq.mp (k8 0 fun _ h => (fQ (r₁ h)).2))
        exact ⟨p, hint.symm ▸ hp, bp⟩⟩
    have hvC := (fQ (hbdF ▸ hv)).1
    have hlk := xw (.union_succ h₁ h₂ h₁₂) hvC
    have pl := y4 hlk; have dl := (hamb.2.2.2 v hvC).1
    refine di (h8 hpU hv) (fun u hu => ?_) fun w hw hne bw => ?_
    · obtain ⟨vu, _, hi⟩ := (y3 hpU.1).mp hu
      simpa [singleton_subset_iff] using (da hpU.1 (by simpa using vu) 2
        (by omega)).trans (hdegU _ (gQ ⟨hi, card_pair (by simpa [eq_comm] using vu)⟩))
    · rw [show q0 (y0 (D₁' ∪ D₂') v) 2 = q3 2 (y0 U v) by
        ext e; rw [← hbdF]; simp only [q0, mem_filter]
        rw [y3 (hbdF.symm ▸ hpU.1)]
        refine ⟨fun ⟨⟨nv, _, hi⟩, c⟩ => (wy hpC.1 (by omega) nv).mpr
          (p6.subset (gQ ⟨hi, by rw [card_insert_of_notMem nv, c]⟩)), fun he => ?_⟩
        have nv := ((y3 hpC.1).mp (fQ he).1).1
        have bf := (wy hpC.1 (by omega) nv).mp he
        exact ⟨⟨nv, card_pos.mp (by rw [(fQ he).2.1]; omega),
          gQ ⟨(fQ bf).1, _, bf, Subset.rfl⟩⟩, (fQ he).2.1⟩]
        at hw ⊢
      obtain ⟨γ, hγ, hb⟩ := s9 hlk 1 (by omega) w (hw.trans vy) bw
      rw [← hb, (o0 pl.1 (by omega) dl (jk (by omega) hlk) hγ (hb ▸ hw)).resolve_left
          (fun h => hne.ne_empty (by simp [← hb, h, p9])),
        j6 pl.1 (by omega) dl]

end F2Homology

section Holonomy
open Finset
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private lemma u8 {G : Type*} [Group G] {X Y : Finset (Finset V)}
    {ω : Finset V → Finset V → G} {H₁ H₂ : Subgroup G} {g : Finset V → G}
    (hXY : X ⊆ Y) (hH : H₁ ≤ H₂) (hg : InGauge Y ω H₁ g) : InGauge X ω H₂ g :=
  fun σ hσ τ hτ r => hH (hg σ (hXY hσ) τ (hXY hτ) r)

omit [DecidableEq V] in
private lemma bl {G : Type*} [Group G] {X : Finset (Finset V)}
    {ω : Finset V → Finset V → G} {g : Finset V → G} (hg : InGauge X ω ⊥ g)
    {σ τ : Finset V} (hσ : σ ∈ X) (hτ : τ ∈ X) (hστ : σ ⊆ τ) : ω σ τ = g σ * (g τ)⁻¹ := by
  rw [← mul_one (g σ), ← Subgroup.mem_bot.mp (hg σ hσ τ hτ hστ)]; group

omit [DecidableEq V] in
private lemma k1 {G : Type*} [Group G] {X : Finset (Finset V)}
    {ω : Finset V → Finset V → G} {g : Finset V → G} (hg : InGauge X ω ⊥ g) (c : G) :
    InGauge X ω ⊥ (fun σ => g σ * c) := fun _ hσ _ hτ r => by
  rw [Subgroup.mem_bot, bl hg hσ hτ r]; group

omit [DecidableEq V] in
private lemma u6 {G : Type*} [Group G] {X : Finset (Finset V)}
    {ω : Finset V → Finset V → G} {H : Subgroup G} {g₁ g₂ : Finset V → G}
    (hg₁ : InGauge X ω H g₁) (hg₂ : InGauge X ω H g₂)
    {σ τ : Finset V} (hσ : σ ∈ X) (hτ : τ ∈ X) (hστ : σ ⊆ τ) :
    (g₁ σ)⁻¹ * g₂ σ ∈ H ↔ (g₁ τ)⁻¹ * g₂ τ ∈ H := by
  rw [show (g₁ τ)⁻¹ * g₂ τ = ((g₁ σ)⁻¹ * ω σ τ * g₁ τ)⁻¹ * ((g₁ σ)⁻¹ * g₂ σ) *
      ((g₂ σ)⁻¹ * ω σ τ * g₂ τ) by group,
    H.mul_mem_cancel_right (hg₂ σ hσ τ hτ hστ),
    H.mul_mem_cancel_left (H.inv_mem (hg₁ σ hσ τ hτ hστ))]
private lemma c8 {G : Type*} [Group G] {d : ℕ}
    {C K : Finset (Finset V)} {ω : Finset V → Finset V → G} {H : Subgroup G}
    {g₁ g₂ : Finset V → G} (hfs : y2 C)
    (hg₁ : InGauge (C \ K) ω H g₁) (hg₂ : InGauge (C \ K) ω H g₂)
    (hd : 1 ≤ d) {t₁ t₂ : Finset V}
    (hp : Relation.ReflTransGen (fun a b => a ∈ q0 C (d + 1) ∧ b ∈ q0 C (d + 1) ∧ g6 d K a b) t₁ t₂)
    (hK : ∀ t ∈ q0 C (d + 1), t ∉ K)
    (h1 : (g₁ t₁)⁻¹ * g₂ t₁ ∈ H) : (g₁ t₂)⁻¹ * g₂ t₂ ∈ H := by
  induction hp with
  | refl => exact h1
  | @tail a b _ h ih =>
    have he := mem_sdiff.mpr ⟨hfs.2 a (fQ h.1).1 _ inter_subset_left
      (card_pos.mp (h.2.2.2.2.1 ▸ hd)), h.2.2.2.2.2⟩
    exact (u6 hg₁ hg₂ he (mem_sdiff.mpr ⟨(fQ h.2.1).1, hK b h.2.1⟩)
      inter_subset_right).mp ((u6 hg₁ hg₂ he
      (mem_sdiff.mpr ⟨(fQ h.1).1, hK a h.1⟩) inter_subset_left).mpr ih)
private lemma k3 {G : Type*} [Group G] {C₁ C₂ K : Finset (Finset V)}
    {ω : Finset V → Finset V → G} {H : Subgroup G} {g₁ g₂ : Finset V → G}
    (hfs₁ : y2 C₁) (hfs₂ : y2 C₂)
    (hg₁ : InGauge (C₁ \ K) ω H g₁) (hg₂ : InGauge (C₂ \ K) ω H g₂)
    (hagree : ∀ σ ∈ (C₁ ∩ C₂) \ K, (g₁ σ)⁻¹ * g₂ σ ∈ H) :
    InGauge ((C₁ ∪ C₂) \ K) ω H (fun σ => if σ ∈ C₁ then g₁ σ else g₂ σ) := fun σ hσ τ hτ r => by
  obtain ⟨σU, σK⟩ := mem_sdiff.mp hσ; obtain ⟨τU, τK⟩ := mem_sdiff.mp hτ
  have n := (mem_union.mp σU).elim (hfs₁.1 σ) (hfs₂.1 σ)
  by_cases τ₁ : τ ∈ C₁
  · have σ₁ := hfs₁.2 τ τ₁ σ r n
    simpa [σ₁, τ₁] using hg₁ σ (mem_sdiff.mpr ⟨σ₁, σK⟩) τ (mem_sdiff.mpr ⟨τ₁, τK⟩) r
  · have τ₂ := (mem_union.mp τU).resolve_left τ₁; have σ₂ := hfs₂.2 τ τ₂ σ r n
    have h2 := hg₂ σ (mem_sdiff.mpr ⟨σ₂, σK⟩) τ (mem_sdiff.mpr ⟨τ₂, τK⟩) r
    by_cases σ₁ : σ ∈ C₁
    · simpa [σ₁, τ₁, mul_assoc] using
        H.mul_mem (hagree σ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨σ₁, σ₂⟩, σK⟩)) h2
    · simpa [σ₁, τ₁] using h2

omit [DecidableEq V] in
private lemma kz {G : Type*} [Group G] {X Y : Finset (Finset V)}
    {ω : Finset V → Finset V → G} (hXY : X ⊆ Y) (hω : IsFlatConnection Y ω) :
    IsFlatConnection X ω :=
  ⟨fun σ h => hω.1 σ (hXY h), fun σ a τ b ρ c => hω.2 σ (hXY a) τ (hXY b) ρ (hXY c)⟩
private lemma ds {G : Type*} [Group G] {s : Finset V} {K : Finset (Finset V)}
    {ω : Finset V → Finset V → G} {z : V} (hzs : z ∈ s) (hzK : ∀ t ∈ K, z ∉ t)
    (hω : IsFlatConnection ((s.powerset.erase ∅) \ K) ω) :
    ∃ g, InGauge ((s.powerset.erase ∅) \ K) ω ⊥ g := by
  have hzX : ({z} : Finset V) ∈ (s.powerset.erase ∅) \ K := mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨by simp, by simp [hzs]⟩, fun h => hzK _ h (by simp)⟩
  have hi {σ} (h : σ ∈ (s.powerset.erase ∅) \ K) : insert z σ ∈ (s.powerset.erase ∅) \ K :=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨by simp, mem_powerset.mpr (insert_subset_iff.mpr
      ⟨hzs, mem_powerset.mp (mem_erase.mp (mem_sdiff.mp h).1).2⟩)⟩, fun m => hzK _ m (by simp)⟩
  refine ⟨fun σ => ω σ (insert z σ) * (ω {z} (insert z σ))⁻¹, fun σ hσ τ hτ r => ?_⟩
  rw [Subgroup.mem_bot, show ω σ τ = ω σ (insert z σ) * ((ω {z} (insert z σ))⁻¹ *
      ω {z} (insert z τ)) * (ω τ (insert z τ))⁻¹ by
    rw [← hω.2 {z} hzX _ (hi hσ) _ (hi hτ) (by simp) (insert_subset_insert z r),
      inv_mul_cancel_left, hω.2 σ hσ _ (hi hσ) _ (hi hτ) (subset_insert z σ)
        (insert_subset_insert z r), ← hω.2 σ hσ τ hτ _ (hi hτ) r (subset_insert z τ),
      mul_inv_cancel_right]]; group
private lemma il {G : Type*} [Group G] {C : Finset (Finset V)}
    (hC : IsHochsterConstructibleFaces 2 C) {ω : Finset V → Finset V → G}
    (hω : IsFlatConnection C ω) : ∃ g, InGauge C ω ⊥ g := by
  suffices ∀ m {C : Finset (Finset V)}, IsHochsterConstructibleFaces m C → m = 2 →
      ∀ {ω : Finset V → Finset V → G}, IsFlatConnection C ω → ∃ g, InGauge C ω ⊥ g
    from this 2 hC rfl hω
  intro m C hC; induction hC with
  | simplex s hs =>
    rintro rfl ω hω; obtain ⟨z, hzs⟩ := card_pos.mp (show 0 < #s by omega)
    simpa using ds (K := ∅) hzs (by simp) (by simpa using hω)
  | union_zero => intro; omega
  | @union_succ d C₁ C₂ h₁ h₂ h₁₂ ih₁ ih₂ _ =>
    intro hm ω hω; obtain rfl : d = 1 := by omega
    have hp := y4 h₁₂; obtain ⟨e₀, he₀⟩ := n7 hp
    obtain ⟨g₁, hg₁⟩ := ih₁ rfl (kz subset_union_left hω)
    obtain ⟨g₂, hg₂⟩ := ih₂ rfl (kz subset_union_right hω)
    have hg₂' := k1 hg₂ ((g₂ e₀)⁻¹ * g₁ e₀)
    have h₁D : InGauge ((C₁ ∩ C₂) \ ∅) ω ⊥ _ := u8 (by simp [inter_subset_left]) le_rfl hg₁
    have h₂D : InGauge ((C₁ ∩ C₂) \ ∅) ω ⊥ _ := u8 (by simp [inter_subset_right]) le_rfl hg₂'
    have hgl := k3 (K := ∅) (y4 h₁).1 (y4 h₂).1
      (by simpa using hg₁) (by simpa using hg₂') fun σ hσ =>
        let ⟨e, he, c, r⟩ := hp.2.2.2 σ (mem_sdiff.mp hσ).1
        (u6 h₁D h₂D hσ (by simp [he]) r).mpr (c8 hp.1 h₁D h₂D le_rfl
            (jk le_rfl h₁₂ e₀ he₀ e (gQ ⟨he, c⟩))
            (by simp) (by simp))
    exact ⟨_, by simpa using hgl⟩
private lemma ck {E : Finset (Finset V)} (hE : ∀ e ∈ E, #e = 2)
    (hacyc : ∀ Z ⊆ E, Z.Nonempty → q7 1 Z ≠ ∅) (hne : E.Nonempty) :
    2 ≤ #((E.biUnion id).filter fun v => #(E.filter (v ∈ ·)) = 1) := by
  set U := E.biUnion id
  have hlt : #(E.powerset) < #((U.image ({·} : V → Finset V)).powerset) := by
    rw [← card_image_of_injOn (f := q7 1) fun A hA B hB q => by_contra fun n =>
      hacyc (symmDiff A B) (o3 (mem_powerset.mp hA) (mem_powerset.mp hB))
        (nonempty_iff_ne_empty.mpr fun h => n (symmDiff_eq_bot.mp h))
        (by rw [w9, q, symmDiff_self, bot_eq_empty])]
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun _ h => ?_, fun q => ?_⟩)
    · obtain ⟨Z, hZ, rfl⟩ := mem_image.mp h; refine mem_powerset.mpr fun s hs => ?_
      obtain ⟨c, o⟩ := x6.mp hs; obtain ⟨v, rfl⟩ := card_eq_one.mp c
      obtain ⟨e, he⟩ := card_pos.mp o.pos; exact mem_image.mpr ⟨v, mem_biUnion.mpr
        ⟨e, mem_powerset.mp hZ (fQ he).1, by simpa using (fQ he).2⟩, rfl⟩
    · obtain ⟨e₀, he₀⟩ := hne; obtain ⟨v₀, hv₀⟩ := card_pos.mp (hE e₀ he₀ ▸ zero_lt_two)
      obtain ⟨Z, hZ, hb⟩ := mem_image.mp (q ▸ mem_powerset.mpr
        (singleton_subset_iff.mpr (mem_image.mpr ⟨v₀, mem_biUnion.mpr ⟨e₀, he₀, hv₀⟩, rfl⟩)))
      have := hb ▸ k8 0 (α := Z) fun e h => hE e (mem_powerset.mp hZ h)
      simp [vq] at this
  rw [card_powerset, card_powerset, card_image_of_injective _ singleton_injective] at hlt
  have := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
  have hsum : ∑ v ∈ U, #(E.filter (v ∈ ·)) = 2 * #E := by
    calc ∑ v ∈ U, #(E.filter (v ∈ ·)) = ∑ e ∈ E, #(U.filter (· ∈ e)) := by
          simp only [card_filter]; exact sum_comm
      _ = ∑ _ ∈ E, 2 := sum_congr rfl fun e he => by
          have hs : e ⊆ U := fun _ h => mem_biUnion.mpr ⟨e, he, h⟩
          rw [filter_mem_eq_inter, inter_eq_right.mpr hs, hE e he]
      _ = 2 * #E := by simp [mul_comm]
  set L₁ := U.filter fun v => #(E.filter (v ∈ ·)) = 1
  have hle : ∑ _ ∈ U, 2 ≤ ∑ v ∈ U, (#(E.filter (v ∈ ·)) + if v ∈ L₁ then 1 else 0) :=
    sum_le_sum fun v hv => by
      obtain ⟨e, he, ve⟩ := mem_biUnion.mp hv
      have : 0 < #(E.filter (v ∈ ·)) := card_pos.mpr ⟨e, gQ ⟨he, ve⟩⟩
      by_cases h1 : #(E.filter (v ∈ ·)) = 1
      · simp [L₁, hv, h1]
      · simp [L₁, h1]; omega
  rw [sum_const, smul_eq_mul, mul_comm _ 2, sum_add_distrib, hsum, sum_boole,
    filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)] at hle
  change 2 * #U ≤ 2 * #E + #L₁ at hle; omega
private lemma io {E : Finset (Finset V)} (hE : ∀ e ∈ E, #e = 2)
    (hac : ∀ Z ⊆ E, Z.Nonempty → q7 1 Z ≠ ∅) (w u : V) (P : Prop) [Decidable P]
    (hl : ∀ z, #(E.filter (z ∈ ·)) = 1 → z = u ∨ (z = w ∧ P ∧ ({w, u} : Finset V) ∈ E)) :
    E ⊆ if P then {{w, u}} else ∅ := by
  have no1 {F} (hF : F ⊆ E) (h : ∀ z, #(F.filter (z ∈ ·)) = 1 → z = u) : F = ∅ :=
    by_contra fun n => not_lt_of_ge ((ck (fun _ m => hE _ (hF m))
      (fun _ s => hac _ (s.trans hF)) (nonempty_iff_ne_empty.mpr n)).trans
      (card_singleton u ▸ card_le_card fun z m => mem_singleton.mpr (h z (fQ m).2)))
      one_lt_two
  split_ifs with hP
  · refine if he : ({w, u} : Finset V) ∈ E then ?_ else by
      simp [no1 Subset.rfl fun z h => (hl z h).resolve_right fun r => he r.2.2]
    have hL : ((E.biUnion id).filter fun v => #(E.filter (v ∈ ·)) = 1) = {w, u} :=
      eq_of_subset_of_card_le (fun z m => by
        rcases hl z (fQ m).2 with rfl | ⟨rfl, _⟩ <;> simp)
        (card_pair (fun q : w = u => by subst q; simpa using hE _ he) ▸ ck hE hac ⟨_, he⟩)
    have h0 := no1 (erase_subset {w, u} E) fun z hz1 => by_contra fun zu => by
      rw [filter_erase] at hz1
      by_cases zw : z = w
      · rw [zw, card_erase_of_mem (gQ ⟨he, by simp⟩),
          (fQ (hL.symm.subset (mem_insert_self w {u}))).2] at hz1; cases hz1
      · rw [erase_eq_of_notMem (by simp [zw, zu])] at hz1
        exact (hl z hz1).elim zu fun r => zw r.1
    exact fun e m => mem_singleton.mpr
      (by_contra fun n => notMem_empty e (h0 ▸ mem_erase.mpr ⟨n, m⟩ : e ∈ ∅))
  · simp [no1 Subset.rfl fun z h => (hl z h).resolve_right fun r => hP r.2.1]
private lemma ip {G : Type*} [Group G] {L : Finset (Finset V)}
    (hfs : y2 L) (hle : ∀ s ∈ L, s.card ≤ 2)
    (hacyc : ∀ Z ⊆ q0 L 2, Z.Nonempty → q7 1 Z ≠ ∅)
    {ω : Finset V → Finset V → G} (hω : IsFlatConnection L ω) :
    ∃ g, InGauge L ω ⊥ g := by
  generalize hn : #(q0 L 2) = n; induction n generalizing L with
  | zero =>
    refine ⟨fun _ => 1, fun σ hσ τ hτ r => ?_⟩
    have c1 {s} (hs : s ∈ L) : #s = 1 := by_contra fun _ => notMem_empty s (card_eq_zero.mp hn ▸
      gQ ⟨hs, by have := (hfs.1 s hs).card_pos; have := hle s hs; omega⟩)
    obtain rfl := eq_of_subset_of_card_le r (by rw [c1 hσ, c1 hτ]); simp [hω.1 σ hσ]
  | succ n ih =>
    obtain ⟨v, hv⟩ := card_pos.mp (zero_lt_two.trans_le (ck
      (fun _ h => (fQ h).2) hacyc (card_pos.mp (hn ▸ Nat.succ_pos n))))
    obtain ⟨ev, hev⟩ := card_eq_one.mp (fQ hv).2
    obtain ⟨evE, vev⟩ := fQ (hev ▸ mem_singleton_self ev)
    have ev2 : #ev = 2 := (fQ evE).2
    obtain ⟨u, hu⟩ := card_eq_one.mp (show #(ev.erase v) = 1 by rw [card_erase_of_mem vev, ev2])
    have hE' : q0 (L.filter (v ∉ ·)) 2 = (q0 L 2).erase ev := by
      ext; simp only [q0, mem_filter, mem_erase]
      exact ⟨fun ⟨⟨m, nv⟩, c⟩ => ⟨fun q => nv (q ▸ vev), m, c⟩, fun ⟨ne, m, c⟩ => ⟨⟨m, fun ve =>
        ne (mem_singleton.mp (hev ▸ gQ ⟨gQ ⟨m, c⟩, ve⟩))⟩, c⟩⟩
    obtain ⟨g', hg'⟩ := ih (L := L.filter (v ∉ ·))
      ⟨fun s h => hfs.1 s (fQ h).1, fun s h t r ht =>
        gQ ⟨hfs.2 s (fQ h).1 t r ht, fun m => (fQ h).2 (r m)⟩⟩
      (fun s h => hle s (fQ h).1) (fun _ h => hacyc _ (h.trans (hE' ▸ erase_subset _ _)))
      (kz (filter_subset _ _) hω)
      (by have hc : #((q0 L 2).erase ev) = _ := card_erase_of_mem evE
          rw [hE', hc, hn]; rfl)
    set g := fun s => if v ∈ s then (if s = {v} then ω {v} ev else 1) * ((ω {u} ev)⁻¹ * g' {u})
      else g' s
    refine ⟨g, fun σ hσ τ hτ r => if q : σ = τ then by subst q; simp [hω.1 σ hσ] else ?_⟩
    by_cases vτ : v ∈ τ
    · have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨r, q⟩)
      have := (hfs.1 σ hσ).card_pos; have := hle τ hτ
      obtain rfl : τ = ev := mem_singleton.mp
        (hev ▸ gQ ⟨gQ ⟨hτ, by omega⟩, vτ⟩)
      obtain ⟨z, rfl⟩ := card_eq_one.mp (show #σ = 1 by omega)
      have ne_v : τ ≠ {v} := fun h => by simpa [ev2] using congrArg card h
      by_cases zv : z = v
      · subst zv; simp [g, vτ, ne_v]
      · obtain rfl : z = u := mem_singleton.mp (hu ▸ mem_erase.mpr ⟨zv, by simpa using r⟩)
        simp [g, vτ, ne_v, Ne.symm zv]
    · have vσ : v ∉ σ := fun h => vτ (r h); simpa only [g, vσ, vτ, ↓reduceIte] using
        hg' σ (gQ ⟨hσ, vσ⟩) τ (gQ ⟨hτ, vτ⟩) r
private def y8 (C : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  C.filter fun σ => σ ≠ {v} ∧ insert v σ ∈ C
private def x8 (D K : Finset (Finset V)) : Finset (Finset V) :=
  (q0 D 2 ∩ K).filter fun e => e ∉ q3 2 D
private lemma dt {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    {Z : Finset (Finset V)} (hZ : Z ⊆ {{u, v}, {v, w}, {w, u}}) (hbd : q7 1 Z = ∅) :
    Z = ∅ ∨ Z = {{u, v}, {v, w}, {w, u}} := by
  have step {a b c : V} (ab : a ≠ b) (bc : b ≠ c)
      (h : ∀ e ∈ Z, e = {a, b} ∨ e = {b, c} ∨ e = {c, a}) (m : ({a, b} : Finset V) ∈ Z) :
      ({b, c} : Finset V) ∈ Z := by_contra fun n =>
    notMem_empty {b} (hbd ▸ x6.mpr ⟨by simp, by
      rw [show Z.filter ({b} ⊆ ·) = {{a, b}} by
        ext e; simp only [mem_filter, singleton_subset_iff, mem_singleton]
        refine ⟨fun ⟨ez, be⟩ => ?_, fun q => q ▸ ⟨m, by simp⟩⟩
        rcases h e ez with rfl | rfl | rfl
        · rfl
        · exact (n ez).elim
        · simp [bc, ab.symm] at be]; simp⟩)
  have hz {e} (m : e ∈ Z) : e = {u, v} ∨ e = {v, w} ∨ e = {w, u} := by simpa using hZ m
  have m1 := step huv hvw fun _ => hz
  have m2 := step hvw huw.symm fun _ m =>
    (hz m).elim (Or.inr ∘ Or.inr) (·.elim Or.inl (Or.inr ∘ Or.inl))
  have m3 := step huw.symm huv fun _ m =>
    (hz m).elim (Or.inr ∘ Or.inl) (·.elim (Or.inr ∘ Or.inr) Or.inl)
  exact if h : ({u, v} : Finset V) ∈ Z then Or.inr (sQ hZ fun _ m => by
    rcases by simpa using m with rfl | rfl | rfl <;> [exact h; exact m1 h; exact m2 (m1 h)])
  else Or.inl (eq_empty_iff_forall_notMem.mpr fun _ m => by
    rcases hz m with rfl | rfl | rfl <;> [exact h m; exact h (m3 (m2 m)); exact h (m3 m)])
private lemma dw {D K : Finset (Finset V)} (hD : w8 D)
    {t₀ : Finset V} (_ht₀ : t₀ ∈ q0 D 3) [DecidablePred fun z => Relation.ReflTransGen
      (fun a b => a ∈ q0 D 3 ∧ b ∈ q0 D 3 ∧ g6 2 K a b) t₀ z] :
    q7 2 ((q0 D 3).filter fun z => Relation.ReflTransGen
      (fun a b => a ∈ q0 D 3 ∧ b ∈ q0 D 3 ∧ g6 2 K a b) t₀ z) ⊆ q3 2 D ∪ x8 D K := fun e he =>
  if hb : e ∈ q3 2 D then mem_union_left _ hb
  else mem_union_right _ (gQ ⟨(mem_union.mp
    (cq hD.1.1 (by omega) hD.2.2.1 he)).resolve_left hb, hb⟩)
private lemma iq {D K : Finset (Finset V)} (hD : w8 D)
    (hemp : x8 D K = ∅) : k0 2 (q0 D 3) K := fun t₁ h₁ t₂ h₂ => by
  classical
  have hall := (o0 hD.1.1 (by omega) hD.2.2.1 hD.2.1
    (filter_subset _ _) (by simpa [hemp] using dw (K := K) hD h₁)).resolve_left
    (nonempty_iff_ne_empty.mp ⟨t₁, gQ ⟨h₁, Relation.ReflTransGen.refl⟩⟩)
  exact (fQ (hall ▸ h₂)).2
private lemma ir {D K : Finset (Finset V)} (hD : w8 D)
    {e₀ : Finset V} (h1 : x8 D K = {e₀}) :
    ∃ t₁ ∈ q0 D 3, ∃ t₂ ∈ q0 D 3, ∀ t ∈ q0 D 3, Relation.ReflTransGen
        (fun a b => a ∈ q0 D 3 ∧ b ∈ q0 D 3 ∧ g6 2 K a b) t₁ t ∨
      Relation.ReflTransGen (fun a b => a ∈ q0 D 3 ∧ b ∈ q0 D 3 ∧ g6 2 K a b) t₂ t := by
  obtain ⟨eDK, nbd⟩ := fQ (h1 ▸ mem_singleton_self e₀)
  obtain ⟨eD, e2⟩ := fQ (mem_inter.mp eDK).1; obtain ⟨ta, m, c, r⟩ := hD.1.2.2.2 e₀ eD
  have : 0 < #(D.filter fun t => #t = 3 ∧ e₀ ⊆ t) := card_pos.mpr ⟨ta, gQ ⟨m, c, r⟩⟩
  have := hD.2.2.1 e₀ (mem_inter.mp eDK).1
  have : #(D.filter fun t => #t = 3 ∧ e₀ ⊆ t) ≠ 1 := fun q => nbd (gQ ⟨eD, e2, q⟩)
  obtain ⟨t₁, t₂, _, hp⟩ := card_eq_two.mp (show #(D.filter fun t => #t = 3 ∧ e₀ ⊆ t) = 2 by omega)
  have fc {t} (ht : t ∈ ({t₁, t₂} : Finset (Finset V))) : t ∈ q0 D 3 :=
    let f := fQ (hp.symm.subset ht); gQ ⟨f.1, f.2.1⟩
  refine ⟨t₁, fc (by simp), t₂, fc (by simp), fun t ht => ?_⟩
  induction hD.2.1 t₁ (fc (by simp)) t ht with
  | refl => exact Or.inl .refl
  | @tail a b _ hab ih =>
    rcases hab with ⟨ha, hb, ca, cb, hi, _⟩
    refine if eK : a ∩ b ∈ K then ?_ else
      (ih ha).imp (·.tail ⟨ha, hb, ca, cb, hi, eK⟩) (·.tail ⟨ha, hb, ca, cb, hi, eK⟩)
    have eF : a ∩ b ∈ q0 D 2 := mem_filter.mpr
      ⟨hD.1.1.2 a (fQ ha).1 _ inter_subset_left (card_pos.mp (by omega)), hi⟩
    have q : a ∩ b = e₀ := mem_singleton.mp (h1.subset (gQ ⟨mem_inter.mpr ⟨eF, eK⟩,
      (dh hD.2.2.1 ha hb (fun q => by simp [q, cb] at hi) eF
        inter_subset_left inter_subset_right).2⟩))
    rcases by simpa using hp.subset (gQ ⟨(fQ hb).1, cb,
      q ▸ inter_subset_right⟩) with rfl | rfl <;> [exact Or.inl .refl; exact Or.inr .refl]
private lemma f4 {u v w : V} {e : Finset V}
    (he : e ∈ triangleCycleFaces u v w) (he2 : e.card = 2) :
    e ∈ ({{u, v}, {v, w}, {w, u}} : Finset (Finset V)) := by
  rcases by simpa [triangleCycleFaces] using he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at he2 ⊢
private lemma o9 {u v w : V} {K : Finset (Finset V)}
    (hK : K ⊆ triangleCycleFaces u v w) {t : Finset V} (ht3 : t.card = 3) : t ∉ K := fun htK => by
  have := card_le_two (a := u) (b := v); have := card_le_two (a := v) (b := w)
  have := card_le_two (a := w) (b := u)
  rcases by simpa [triangleCycleFaces] using hK htK with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | simp at ht3 | omega
private lemma dz {D K : Finset (Finset V)} (hD : w8 D)
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hK : K ⊆ triangleCycleFaces u v w)
    {t₀ : Finset V} (ht₀ : t₀ ∈ q0 D 3)
    [DecidablePred (aw 2 (q0 D 3) K t₀)] :
    (∃ t ∈ q0 D 3, ∃ b ∈ q3 2 D \ K, b ⊆ t ∧ aw 2 (q0 D 3) K t₀ t) ∨
      (q7 2 ((q0 D 3).filter (aw 2 (q0 D 3) K t₀)) = {{u, v}, {v, w}, {w, u}} ∧
        ({{u, v}, {v, w}, {w, u}} : Finset (Finset V)) ⊆ q0 D 2 ∩ K) := by
  set comp := (q0 D 3).filter (aw 2 (q0 D 3) K t₀)
  refine if hex : ∃ b ∈ q7 2 comp, b ∈ q3 2 D \ K then
    let ⟨b, bc, bd⟩ := hex; let ⟨t, ht⟩ := card_pos.mp (x6.mp bc).2.pos
    let f := fQ (fQ ht).1; Or.inl ⟨t, f.1, b, bd, (fQ ht).2, f.2⟩
  else Or.inr ?_
  have hsK : q7 2 comp ⊆ q0 D 2 ∩ K := fun e he =>
    (mem_union.mp (dw hD ht₀ he)).elim (fun hb => mem_inter.mpr
      ⟨vy hb, by_contra fun n => hex ⟨e, he, mem_sdiff.mpr ⟨hb, n⟩⟩⟩)
      fun h => (fQ h).1
  have hall := (dt huv hvw huw (fun _ h => f4 (hK (mem_inter.mp (hsK h)).2)
      (fQ (mem_inter.mp (hsK h)).1).2)
    (k8 1 fun _ h => (fQ (fQ h).1).2)).resolve_left fun h0 =>
      notMem_empty t₀ (hD.2.2.2.2.1 comp (filter_subset _ _) h0 ▸ gQ ⟨ht₀, .refl⟩)
  exact ⟨hall, hall ▸ hsK⟩
private lemma iu {G : Type*} [Group G] {D K : Finset (Finset V)}
    (hD : w8 D) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hK : K ⊆ triangleCycleFaces u v w)
    (hnot3 : ¬ ({{u, v}, {v, w}, {w, u}} : Finset (Finset V)) ⊆ q0 D 2 ∩ K)
    {ω : Finset V → Finset V → G} {H : Subgroup G} {g₁ g₂ : Finset V → G}
    (hg₁ : InGauge (D \ K) ω H g₁) (hg₂ : InGauge (D \ K) ω H g₂)
    (hbd : ∀ b ∈ q3 2 D \ K, (g₁ b)⁻¹ * g₂ b ∈ H) :
    ∀ σ ∈ D \ K, (g₁ σ)⁻¹ * g₂ σ ∈ H := fun σ hσ => by
  classical
  have hK3 (t) (ht : t ∈ q0 D 3) := o9 hK (fQ ht).2
  obtain ⟨t₀, ht₀, c₀, r₀⟩ := hD.1.2.2.2 σ (mem_sdiff.mp hσ).1
  have m₀ : t₀ ∈ q0 D 3 := gQ ⟨ht₀, c₀⟩
  obtain ⟨t, ht, b, bd, bt, hp⟩ := (dz hD huv hvw huw hK m₀).resolve_right fun h => hnot3 h.2
  exact (u6 hg₁ hg₂ hσ (mem_sdiff.mpr ⟨ht₀, hK3 t₀ m₀⟩) r₀).mpr
    (c8 hD.1.1 hg₁ hg₂ (by omega) (rj hp) hK3
      ((u6 hg₁ hg₂ (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl bd)
        (mem_sdiff.mpr ⟨(fQ ht).1, hK3 t ht⟩) bt).mp (hbd b bd)))
private lemma iw {G : Type*} [Group G] {C₁ C₂ K : Finset (Finset V)}
    (hfs₁ : y2 C₁) (hfs₂ : y2 C₂) (hD : w8 (C₁ ∩ C₂))
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hK : K ⊆ triangleCycleFaces u v w)
    {ω : Finset V → Finset V → G} {g₁ g₂ : Finset V → G}
    (hg₁ : InGauge (C₁ \ K) ω ⊥ g₁) (hg₂ : InGauge (C₂ \ K) ω ⊥ g₂)
    (hbd : ∀ b ∈ q3 2 (C₁ ∩ C₂) \ K, g₁ b = g₂ b) :
    IsGaugeCyclic ((C₁ ∪ C₂) \ K) ω := by
  classical
  set D := C₁ ∩ C₂; set T := q0 D 3
  have hK3 (t) (ht : t ∈ T) : t ∉ K := o9 hK (fQ ht).2
  have h₁D : InGauge (D \ K) ω ⊥ g₁ :=
    u8 (sdiff_subset_sdiff inter_subset_left Subset.rfl) le_rfl hg₁
  have h₂D : InGauge (D \ K) ω ⊥ g₂ :=
    u8 (sdiff_subset_sdiff inter_subset_right Subset.rfl) le_rfl hg₂
  let Reach (x) := ∃ t ∈ T, ∃ b ∈ q3 2 D \ K, b ⊆ t ∧ aw 2 T K x t
  set γ : G := if h : ∃ ti ∈ T, ¬ Reach ti then (g₁ h.choose)⁻¹ * g₂ h.choose else 1
  refine ⟨γ, _, k3 hfs₁ hfs₂ (u8 Subset.rfl bot_le hg₁) (u8 Subset.rfl bot_le hg₂) fun σ hσ => ?_⟩
  obtain ⟨t₀, ht₀, c₀, r₀⟩ := hD.1.2.2.2 σ (mem_sdiff.mp hσ).1
  have m₀ : t₀ ∈ T := gQ ⟨ht₀, c₀⟩
  refine (u6 (u8 Subset.rfl bot_le h₁D)
    (u8 Subset.rfl bot_le h₂D) hσ (mem_sdiff.mpr ⟨ht₀, hK3 t₀ m₀⟩) r₀).mpr ?_
  by_cases hR : Reach t₀
  · obtain ⟨t, ht, b, bd, bt, hp⟩ := hR
    exact Subgroup.mem_bot.mp (c8 hD.1.1 h₁D h₂D (by omega) (rj hp)
      hK3 ((u6 h₁D h₂D (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl bd)
        (mem_sdiff.mpr ⟨(fQ ht).1, hK3 t ht⟩) bt).mp (by simp [hbd b bd]))) ▸ one_mem _
  · have hex : ∃ ti ∈ T, ¬ Reach ti := ⟨t₀, m₀, hR⟩
    obtain ⟨hti, nRi⟩ := hex.choose_spec; set ti := hex.choose
    have cb {x} (hx : x ∈ T) (nr : ¬ Reach x) := ((dz hD huv hvw huw hK hx).resolve_left nr).1
    let comp (x) := T.filter (aw 2 T K x)
    have heq : comp ti = comp t₀ := symmDiff_eq_bot.mp (by
      rw [bot_eq_empty]; exact hD.2.2.2.2.1 _ (o3 (filter_subset _ _) (filter_subset _ _))
        (by rw [w9, cb hti nRi, cb m₀ hR, symmDiff_self, bot_eq_empty]))
    have hbot := Subgroup.mem_bot.mp (c8 hD.1.1 h₁D (k1 h₂D ((g₂ ti)⁻¹ * g₁ ti)) (by omega)
      (fQ (heq.symm.subset (gQ ⟨m₀, .refl⟩))).2 hK3 (by simp))
    simp only [γ, dif_pos hex]
    rw [show (g₁ t₀)⁻¹ * g₂ t₀ = ((g₁ t₀)⁻¹ * (g₂ t₀ * ((g₂ ti)⁻¹ * g₁ ti))) *
      ((g₁ ti)⁻¹ * g₂ ti) by group, hbot, one_mul]; exact Subgroup.mem_zpowers _
private lemma ix {L : Finset (Finset V)} (hL : qq L)
    (x : Finset V) : k0 1 (q0 L 2) {x} := fun e₁ h₁ e₂ h₂ => by
  classical
  obtain ⟨hd, hb0⟩ := oy hL.2.2
  set comp := (q0 L 2).filter (aw 1 (q0 L 2) {x} e₁)
  have hle : #(q7 1 comp) ≤ 1 := (card_le_card ((cq hL.1.1 le_rfl hd).trans
    (by rw [hb0, empty_union]; exact inter_subset_right))).trans (card_singleton x).le
  obtain ⟨m, hm⟩ := vq.mp (k8 0 (α := comp) fun _ h => (fQ (fQ h).1).2)
  have h0 : q7 1 comp = ∅ := card_eq_zero.mp (by rw [hm] at hle ⊢; omega)
  have hall := (o0 hL.1.1 le_rfl hd hL.2.1 (γ := comp)
    (filter_subset _ _) (by rw [h0]; exact empty_subset _)).resolve_left
    (nonempty_iff_ne_empty.mp ⟨e₁, gQ ⟨h₁, .refl⟩⟩)
  exact (fQ (hall ▸ h₂)).2
private lemma iy {G : Type*} [Group G] {S K : Finset (Finset V)}
    (hS : f5 S) {v u w : V} (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w)
    (hvS : ({v} : Finset V) ∈ S) (hvK : ({v} : Finset V) ∈ K)
    {ω : Finset V → Finset V → G} {H : Subgroup G} {gv : Finset V → G}
    (hω : IsFlatConnection (S \ K) ω)
    (hgv : InGauge (y8 S v \ K) ω H gv)
    (hcase : (K ⊆ {{v}, {u}, {w}} ∧
        (({w} : Finset V) ∈ S → ∃ gw, InGauge (S.filter fun s => w ∈ s ∧ 2 ≤ s.card) ω ⊥ gw)) ∨
      (K = {{v}, {u}, {w}, {w, u}} ∧ ({w, u} : Finset V) ∈ S)) :
    ∃ g, InGauge (S \ K) ω H g ∧ ∀ σ ∈ y8 S v \ K, g σ = gv σ := by
  classical
  have hKs : K ⊆ {{v}, {u}, {w}, {w, u}} := hcase.elim (fun h => h.1.trans fun x hx => by
      rcases by simpa using hx with rfl | rfl | rfl <;> simp) fun h => h.1.subset
  have hK3 {t : Finset V} (ht : #t = 3) : t ∉ K := fun h => by
    have := card_le_two (a := w) (b := u)
    rcases by simpa using hKs h with rfl | rfl | rfl | rfl <;> first | simp at ht | omega
  have hK2 {e : Finset V} (he2 : #e = 2) (heK : e ∈ K) :
      e = {w, u} ∧ K = {{v}, {u}, {w}, {w, u}} := by
    rcases hcase with ⟨h, _⟩ | ⟨rfl, _⟩
    · rcases by simpa using h heK with rfl | rfl | rfl <;> simp at he2
    · rcases by simpa using heK with rfl | rfl | rfl | rfl <;> simp at he2 ⊢
  have hdS (s) (hs : s ∈ q0 S 2) := (hS.2.2.1 s hs).le
  set T3 := q0 S 3; set Tsv := T3.filter (v ∉ ·)
  set Esv := (q0 S 2).filter (v ∉ ·)
  obtain ⟨t₀, t₀S, t₀3, vt₀'⟩ := hS.1.2.2.2 {v} hvS
  have t₀m : t₀ ∈ T3 := gQ ⟨t₀S, t₀3⟩; have vt₀ : v ∈ t₀ := by simpa using vt₀'
  have fromL {z r} (hr : r ∈ q0 (y0 S z) 2) : insert z r ∈ T3 :=
    let ⟨hz, _, hi⟩ := (y3 hS.1.1).mp (fQ hr).1
    gQ ⟨hi, by rw [card_insert_of_notMem hz, (fQ hr).2]⟩
  have hfill {Z} (hZ : Z ⊆ Esv) (h0 : q7 1 Z = ∅) : ∃ Φ ⊆ Tsv, q7 2 Φ = Z := by
    obtain ⟨Ψ, hΨ, hb⟩ := hS.2.2.2.2 Z (hZ.trans (filter_subset _ _)) h0
    set Φ := if t₀ ∈ Ψ then symmDiff Ψ T3 else Ψ
    have hΦ : Φ ⊆ T3 := by dsimp only [Φ]; split_ifs; exacts [o3 hΨ Subset.rfl, hΨ]
    have hΦb : q7 2 Φ = Z := by
      dsimp only [Φ]; split_ifs; · rw [w9, hb, dq hS, bi]
      · exact hb
    have hnot {q} (hq : aw 1 (q0 (y0 S v) 2) ∅ (t₀.erase v) q) : insert v q ∉ Φ := by
      induction hq with
      | refl => rw [insert_erase vt₀]; by_cases h : t₀ ∈ Ψ <;> simp [Φ, h, mem_symmDiff, t₀m]
      | @tail x y _ hxy ih =>
        refine fun yΦ => (fQ (hZ (hΦb ▸ x6.mpr ?_))).2 (mem_insert_self v (x ∩ y))
        have e2 : #(insert v (x ∩ y)) = 2 := by
          rw [card_insert_of_notMem fun h => ((y3 hS.1.1).mp
            (fQ hxy.1).1).1 (inter_subset_left h), hxy.2.2.2.2.1]
        exact ⟨e2, by rw [(bj hdS hΦ yΦ (fromL hxy.1) ih (mem_filter.mpr
          ⟨hS.1.1.2 _ (fQ (fromL hxy.1)).1 _ (insert_subset_insert v inter_subset_left)
            (by simp), e2⟩) (insert_subset_insert v inter_subset_right)
          (insert_subset_insert v inter_subset_left)).1]; simp⟩
    exact ⟨Φ, fun t ht => gQ ⟨hΦ ht, fun vt => hnot ((hS.2.2.2.1 v hvS).2.1 _
      (p7 hS.1.1 (by omega) t₀m vt₀) _
      (p7 hS.1.1 (by omega) (hΦ ht) vt)) (by rwa [insert_erase vt])⟩, hΦb⟩
  let ev (gt : Finset V → G) (e t : Finset V) : G := if v ∈ t then gv e else ω e t * gt t
  let Ok (m : G → Prop) (gt : Finset V → G) (e : Finset V) : Prop :=
    ∀ t₁ ∈ T3, ∀ t₂ ∈ T3, e ⊆ t₁ → e ⊆ t₂ → m ((ev gt e t₁)⁻¹ * ev gt e t₂)
  obtain ⟨gt, hgt⟩ : ∃ gt, ∀ Φ ⊆ Tsv, Φ.Nonempty → ∃ e ∈ q7 2 Φ, e ∉ K ∧ Ok (· = 1) gt e := by
    have go (k) (A : Finset (Finset V)) (gt : Finset V → G) (hA : A ⊆ Tsv) (hk : #(Tsv \ A) = k)
        (hnd : ∀ Φ ⊆ A, Φ.Nonempty → ∃ e ∈ q7 2 Φ, e ∉ K ∧
          (∀ r ∈ Tsv, e ⊆ r → r ∈ A) ∧ Ok (· = 1) gt e) :
        ∃ gt', ∀ Φ ⊆ Tsv, Φ.Nonempty → ∃ e ∈ q7 2 Φ, e ∉ K ∧ Ok (· = 1) gt' e := by
      induction k generalizing A gt with
      | zero =>
        refine ⟨gt, fun Φ s n => ?_⟩
        obtain ⟨e, a, b, _, d⟩ :=
          hnd Φ (s.trans (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk))) n
        exact ⟨e, a, b, d⟩
      | succ k ih =>
        have hs3 : Tsv \ A ⊆ T3 := sdiff_subset.trans (filter_subset _ _)
        obtain ⟨e, ebd, eK⟩ : ∃ e ∈ q7 2 (Tsv \ A), e ∉ K := by_contra fun no => by
          push Not at no
          rcases subset_singleton_iff.mp (fun e h => mem_singleton.mpr
              (hK2 (x6.mp h).1 (no e h)).1 : q7 2 (Tsv \ A) ⊆ {{w, u}})
            with h0 | h1
          · exact (fQ (sdiff_subset (((fw hS hs3 h0).resolve_left
              (card_pos.mp (hk ▸ Nat.succ_pos k)).ne_empty).symm.subset t₀m))).2 vt₀
          · simpa [h1, bh huw.symm] using k8 1 fun _ h => (fQ (hs3 h)).2
        obtain ⟨eS, e1⟩ := (p8 hdS hS.1.1 (by omega) hs3).mp ebd
        obtain ⟨c, ceq⟩ := card_eq_one.mp e1
        obtain ⟨cΦ, ec⟩ := fQ (ceq ▸ mem_singleton_self c)
        obtain ⟨cT, cA⟩ := mem_sdiff.mp cΦ; obtain ⟨c3, vc⟩ := fQ cT
        obtain ⟨x, y, xy, hp⟩ := card_eq_two.mp (hS.2.2.1 e eS)
        have mem2 {r} (hr : r ∈ T3) (s : e ⊆ r) : r = x ∨ r = y := by
          simpa using hp.subset (gQ ⟨(fQ hr).1, (fQ hr).2, s⟩)
        set a := if c = x then y else x
        have ca : c ≠ a := by rcases mem2 c3 ec with rfl | rfl <;> simp [a, xy, xy.symm]
        set gt' := fun r => if r = c then (ω e c)⁻¹ * ev gt e a else gt r
        have eq_e {r} (hr : r ∈ T3) (s : e ⊆ r) : ev gt' e r = ev gt e a := by
          have : r = c ∨ r = a := by
            rcases mem2 c3 ec with rfl | rfl <;> rcases mem2 hr s with rfl | rfl <;>
              simp [a, xy.symm]
          rcases this with rfl | rfl
          · simp [ev, gt', vc]
          · by_cases va : v ∈ a <;> simp [ev, gt', va, ca.symm]
        refine ih (insert c A) gt' (insert_subset_iff.mpr ⟨cT, hA⟩)
          (by rw [sdiff_insert, card_erase_of_mem cΦ]; omega) fun Φ hΦ hne => ?_
        by_cases heΦ : e ∈ q7 2 Φ
        · exact ⟨e, heΦ, eK, fun r hr s => if m : r ∈ A then mem_insert_of_mem m else
            mem_insert.mpr (Or.inl (mem_singleton.mp (ceq ▸ mem_filter.mpr
              ⟨mem_sdiff.mpr ⟨hr, m⟩, s⟩))), fun _ a _ b c d => by simp [eq_e a c, eq_e b d]⟩
        · obtain ⟨e', he', e'K, rA, ok'⟩ := hnd (Φ.erase c) (subset_insert_iff.mp hΦ)
            (if mc : c ∈ Φ then by
              obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp fun o =>
                heΦ (x6.mpr ⟨(fQ eS).2, o⟩)
              have : 0 < #(Φ.filter (e ⊆ ·)) := card_pos.mpr ⟨c, gQ ⟨mc, ec⟩⟩
              obtain ⟨z, hz, zc⟩ := exists_mem_ne (show 1 < #(Φ.filter (e ⊆ ·)) by omega) c
              exact ⟨z, mem_erase.mpr ⟨zc, (fQ hz).1⟩⟩
             else (erase_eq_of_notMem mc).symm ▸ hne)
          have old {r} (hr : r ∈ T3) (s : e' ⊆ r) : ev gt' e' r = ev gt e' r :=
            if vr : v ∈ r then by simp [ev, vr] else by simp [ev, gt', vr,
              show r ≠ c from fun q => cA (q ▸ rA r (gQ ⟨hr, vr⟩) s)]
          refine ⟨e', ?_, e'K, fun r hr s => mem_insert_of_mem (rA r hr s),
            fun _ h₁ _ h₂ s1 s2 => by rw [old h₁ s1, old h₂ s2]; exact ok' _ h₁ _ h₂ s1 s2⟩
          rw [x6, filter_erase, erase_eq_of_notMem fun h => cA (rA c cT (fQ h).2)] at he'
          exact x6.mpr he'
    exact go _ ∅ (fun _ => 1) (by simp) rfl fun _ h n => (n.ne_empty (subset_empty.mp h)).elim
  set E' := Esv \ (Esv \ K).filter (Ok (· ∈ H) gt)
  have hE'2 (e) (he : e ∈ E') : #e = 2 := (fQ (fQ (mem_sdiff.mp he).1).1).2
  have hE'ac (Z) (hZ : Z ⊆ E') (hne : Z.Nonempty) : q7 1 Z ≠ ∅ := fun h0 => by
    obtain ⟨Φ, hΦ, hb⟩ := hfill (hZ.trans sdiff_subset) h0
    obtain ⟨e, he, eK, ok⟩ := hgt Φ hΦ (nonempty_iff_ne_empty.mpr fun q =>
      hne.ne_empty (by simp [← hb, q, p9]))
    obtain ⟨eE, nG⟩ := mem_sdiff.mp (hZ (hb ▸ he))
    exact nG (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨eE, eK⟩, fun _ a _ b c d => ok _ a _ b c d ▸ H.one_mem⟩)
  have hps {s} (hs : s ∈ S) (h2 : 2 ≤ #s) (hi : insert v s ∈ S) (nK : s ∉ K) :
      s ∈ y8 S v \ K := mem_sdiff.mpr
    ⟨gQ ⟨hs, fun q => by rw [q, card_singleton] at h2; omega, hi⟩, nK⟩
  have hstar {z : V} {gz : Finset V → G} (hzS : ({z} : Finset V) ∈ S) (zv : z ≠ v)
      (noK : ∀ e ∈ q0 S 2, z ∈ e → e ∉ K)
      (hgz : InGauge (S.filter fun s => z ∈ s ∧ 2 ≤ #s) ω ⊥ gz) (es : Finset V)
      (hgood : ∀ e ∈ Esv, z ∈ e → e ≠ es → Ok (· ∈ H) gt e) :
      let pz (t) := if v ∈ t then (gz {v, z})⁻¹ * gv {v, z} else (gz t)⁻¹ * gt t
      (∀ t₁ ∈ T3, ∀ t₂ ∈ T3, z ∈ t₁ → z ∈ t₂ → (pz t₁)⁻¹ * pz t₂ ∈ H) ∧
        ∀ e ∈ Esv, z ∈ e → Ok (· ∈ H) gt e := by
    intro pz
    have ge {σ τ} (a : σ ∈ S) (b : τ ∈ S) (hz : z ∈ σ) (h2 : 2 ≤ #σ) (r : σ ⊆ τ) :
        ω σ τ = gz σ * (gz τ)⁻¹ := bl hgz (gQ ⟨a, hz, h2⟩)
      (gQ ⟨b, r hz, h2.trans (card_le_card r)⟩) r
    have hrel {e t} (he : e ∈ Esv) (ze : z ∈ e) (ht : t ∈ T3) (et : e ⊆ t) :
        ((gz e)⁻¹ * ev gt e t)⁻¹ * pz t ∈ H := by
      obtain ⟨eS, ve⟩ := fQ he; obtain ⟨eIn, e2⟩ := fQ eS
      obtain ⟨tS, t3⟩ := fQ ht; by_cases vt : v ∈ t
      · have sub : {v, z} ⊆ t := insert_subset_iff.mpr ⟨vt, by simpa using et ze⟩
        have vz := hS.1.1.2 t tS _ sub (by simp); have vz2 := card_pair zv.symm
        have iv := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨vt, et⟩)
          (by rw [card_insert_of_notMem ve, e2, t3])
        have tp := hps tS (by omega) ((insert_eq_of_mem vt).symm ▸ tS) (hK3 t3)
        simp only [ev, pz, vt, ↓reduceIte]; rw [show ((gz e)⁻¹ * gv e)⁻¹ *
          ((gz {v, z})⁻¹ * gv {v, z}) = ((gv e)⁻¹ * ω e t * gv t) *
          ((gv {v, z})⁻¹ * ω {v, z} t * gv t)⁻¹ by
          rw [ge eIn tS ze e2.ge et, ge vz tS (by simp) vz2.ge sub]; group]
        exact H.mul_mem (hgv e (hps eIn e2.ge (iv ▸ tS) (noK e eS ze)) t tp et) (H.inv_mem
          (hgv _ (hps vz vz2.ge (by simpa) (noK _ (gQ ⟨vz, vz2⟩) (by simp))) t tp sub))
      · simp only [ev, pz, vt, ↓reduceIte, ge eIn tS ze e2.ge et]
        rw [show ((gz e)⁻¹ * (gz e * (gz t)⁻¹ * gt t))⁻¹ * ((gz t)⁻¹ * gt t) = 1 by group]
        exact H.one_mem
    have hiff {e t₁ t₂} (he : e ∈ Esv) (ze : z ∈ e) (h₁ : t₁ ∈ T3) (h₂ : t₂ ∈ T3)
        (s1 : e ⊆ t₁) (s2 : e ⊆ t₂) : (ev gt e t₁)⁻¹ * ev gt e t₂ ∈ H ↔ (pz t₁)⁻¹ * pz t₂ ∈ H := by
      rw [show (pz t₁)⁻¹ * pz t₂ = (((gz e)⁻¹ * ev gt e t₁)⁻¹ * pz t₁)⁻¹ *
        ((ev gt e t₁)⁻¹ * ev gt e t₂) * (((gz e)⁻¹ * ev gt e t₂)⁻¹ * pz t₂) by group,
        H.mul_mem_cancel_right (hrel he ze h₂ s2),
        H.mul_mem_cancel_left (H.inv_mem (hrel he ze h₁ s1))]
    have hall (t₁) (h₁ : t₁ ∈ T3) (t₂) (h₂ : t₂ ∈ T3) (z1 : z ∈ t₁) (z2 : z ∈ t₂) :
        (pz t₁)⁻¹ * pz t₂ ∈ H := by
      have go {q} (hq : aw 1 (q0 (y0 S z) 2) {es.erase z} (t₁.erase z) q) :
          (pz t₁)⁻¹ * pz (insert z q) ∈ H := by
        induction hq with
        | refl => simp [insert_erase z1, H.one_mem]
        | @tail a b _ hab ih =>
          set e := insert z a ∩ insert z b
          have eq : e = insert z (a ∩ b) := by
            ext x; simp only [e, mem_inter, mem_insert, or_and_left]
          refine if ve : v ∈ e then by simpa [pz, inter_subset_left ve, inter_subset_right ve]
            using ih else ?_
          have za : z ∉ a ∩ b := fun h =>
            ((y3 hS.1.1).mp (fQ hab.1).1).1 (inter_subset_left h)
          have eE : e ∈ Esv := gQ ⟨mem_filter.mpr
            ⟨hS.1.1.2 _ (fQ (fromL hab.1)).1 e inter_subset_left (by simp [eq]),
             by rw [eq, card_insert_of_notMem za, hab.2.2.2.2.1]⟩, ve⟩
          have ze : z ∈ e := eq ▸ mem_insert_self z _
          simpa [mul_assoc] using H.mul_mem ih ((hiff eE ze (fromL hab.1) (fromL hab.2.1)
            inter_subset_left inter_subset_right).mp (hgood e eE ze
            (fun q => hab.2.2.2.2.2 (by simp [← q, eq, erase_insert za]))
            _ (fromL hab.1) _ (fromL hab.2.1) inter_subset_left inter_subset_right))
      simpa [insert_erase z2] using go (ix (hS.2.2.2.1 z hzS) (es.erase z)
        _ (p7 hS.1.1 (by omega) h₁ z1)
        _ (p7 hS.1.1 (by omega) h₂ z2))
    exact ⟨hall, fun e he ze _ h₁ _ h₂ s1 s2 =>
      (hiff he ze h₁ h₂ s1 s2).mpr (hall _ h₁ _ h₂ (s1 ze) (s2 ze))⟩
  have noK_of {z : V} (zK : ({z} : Finset V) ∉ K) (e) (he : e ∈ q0 S 2) (ze : z ∈ e) :
      e ∉ K := fun eK => by
    obtain ⟨rfl, rfl⟩ := hK2 (fQ he).2 eK
    rcases by simpa using ze with rfl | rfl <;> exact zK (by simp)
  have hfree {z : V} (zX : ({z} : Finset V) ∈ S \ K) :
      InGauge (S.filter fun s => z ∈ s ∧ 2 ≤ #s) ω ⊥ (fun s => (ω {z} s)⁻¹) := fun σ hσ τ hτ r => by
    have hm {s} (hs : s ∈ S.filter fun s => z ∈ s ∧ 2 ≤ #s) : s ∈ S \ K :=
      let ⟨sS, zs, h2⟩ := fQ hs; mem_sdiff.mpr ⟨sS, if c : #s = 2 then
        noK_of (mem_sdiff.mp zX).2 s (gQ ⟨sS, c⟩) zs
      else hK3 (by have := hS.1.2.2.1 s sS; omega)⟩
    rw [Subgroup.mem_bot, inv_inv, mul_assoc, ← mul_assoc (ω {z} σ),
      hω.2 {z} zX σ (hm hσ) τ (hm hτ) (by simpa using (fQ hσ).2.1) r, mul_inv_cancel]
  have memE' {e} (eE : e ∈ Esv) (ng : ¬ (e ∈ Esv \ K ∧ Ok (· ∈ H) gt e)) : e ∈ E' :=
    mem_sdiff.mpr ⟨eE, fun h => ng ⟨(fQ h).1, (fQ h).2⟩⟩
  have hgood (e) (he : e ∈ Esv \ K) : Ok (· ∈ H) gt e := by_contra fun hg => by
    have hs := io hE'2 hE'ac w u (({w, u} : Finset V) ∈ K) (fun z hz1 =>
      if zu : z = u then Or.inl zu else Or.inr (by_contra fun hn => by
        obtain ⟨es, hes⟩ := card_eq_one.mp hz1
        obtain ⟨eE', zes⟩ := fQ (hes ▸ mem_singleton_self es)
        have eE := (mem_sdiff.mp eE').1; have zv : z ≠ v := fun q => (fQ eE).2 (q ▸ zes)
        have zS := hS.1.1.2 es (fQ (fQ eE).1).1 {z} (by simpa) (by simp)
        obtain ⟨noK, gz, hgz⟩ : (∀ s ∈ q0 S 2, z ∈ s → s ∉ K) ∧
            ∃ gz, InGauge (S.filter fun s => z ∈ s ∧ 2 ≤ #s) ω ⊥ gz :=
          if zK : ({z} : Finset V) ∈ K then by
            rcases by simpa using hKs zK with rfl | rfl | rfl | q
            · exact (zv rfl).elim
            · exact (zu rfl).elim
            · rcases hcase with ⟨hK0, hgw⟩ | ⟨rfl, wuS⟩
              · exact ⟨fun s hs _ sK => by
                  rcases by simpa using hK0 sK with rfl | rfl | rfl <;>
                    simpa using (fQ hs).2, hgw zS⟩
              · exact (hn ⟨rfl, by simp, memE' (gQ ⟨mem_filter.mpr
                  ⟨wuS, card_pair huw.symm⟩, by simp [hvw, hvu]⟩)
                  fun h => (mem_sdiff.mp h.1).2 (by simp)⟩).elim
            · simpa [card_pair huw.symm] using congrArg card q
          else ⟨noK_of zK, _, hfree (mem_sdiff.mpr ⟨zS, zK⟩)⟩
        exact (mem_sdiff.mp eE').2 (gQ ⟨mem_sdiff.mpr
          ⟨eE, noK es (fQ eE).1 zes⟩, (hstar zS zv noK hgz es fun s hs zs ne =>
            by_contra fun g => ne (mem_singleton.mp (hes ▸ mem_filter.mpr
              ⟨memE' hs fun h => g h.2, zs⟩))).2 es eE zes⟩)))
      (memE' (mem_sdiff.mp he).1 fun h => hg h.2)
    split_ifs at hs with hP
    · exact (mem_sdiff.mp he).2 (mem_singleton.mp hs ▸ hP)
    · exact notMem_empty e hs
  set PS := y8 S v \ K
  let pk (σ) := if h : ∃ t ∈ Tsv, σ ⊆ t then h.choose else ∅
  have hpk {σ} (a : σ ∈ S \ K) (b : σ ∉ PS) : pk σ ∈ Tsv ∧ σ ⊆ pk σ := by
    obtain ⟨σS, σK⟩ := mem_sdiff.mp a; obtain ⟨t, m, c, r⟩ := hS.1.2.2.2 σ σS
    have h : ∃ t ∈ Tsv, σ ⊆ t := ⟨t, gQ ⟨gQ ⟨m, c⟩, fun vt =>
      b (mem_sdiff.mpr ⟨gQ ⟨σS, fun q => σK (q ▸ hvK),
        hS.1.1.2 t m _ (insert_subset_iff.mpr ⟨vt, r⟩) (by simp)⟩, σK⟩)⟩, r⟩
    simpa only [pk, dif_pos h] using h.choose_spec
  refine ⟨fun σ => if σ ∈ PS then gv σ else ω σ (pk σ) * gt (pk σ), fun σ hσ τ hτ hστ => ?_,
    fun _ h => if_pos h⟩
  obtain ⟨σS, σK⟩ := mem_sdiff.mp hσ
  by_cases τp : τ ∈ PS
  · have σp : σ ∈ PS := mem_sdiff.mpr ⟨gQ ⟨σS, fun q => σK (q ▸ hvK),
      hS.1.1.2 _ (fQ (mem_sdiff.mp τp).1).2.2 _ (insert_subset_insert v hστ) (by simp)⟩,
      σK⟩
    simpa only [σp, τp, ↓reduceIte] using hgv σ σp τ τp hστ
  · obtain ⟨tτ, τt⟩ := hpk hτ τp; obtain ⟨t3m, vτ⟩ := fQ tτ
    simp only [τp, ↓reduceIte, ← mul_assoc _ (ω τ _), mul_assoc _ (ω σ τ), hω.2 σ hσ τ hτ _
      (mem_sdiff.mpr ⟨(fQ t3m).1, hK3 (fQ t3m).2⟩) hστ τt]
    have σt := hστ.trans τt; have vσ : v ∉ σ := fun h => vτ (σt h)
    have t3c : #(pk τ) = 3 := (fQ t3m).2
    have := (hS.1.1.1 σ σS).card_pos; have := card_le_card σt
    by_cases h1 : #σ = 1
    · obtain ⟨z, rfl⟩ := card_eq_one.mp h1; have zv : z ≠ v := by simpa [eq_comm] using vσ
      have hall := (hstar σS zv (noK_of σK) (hfree hσ) ∅ fun e he ze _ =>
        hgood e (mem_sdiff.mpr ⟨he, noK_of σK e (fQ he).1 ze⟩)).1
      by_cases zp : ({z} : Finset V) ∈ PS
      · have vz := (fQ (mem_sdiff.mp zp).1).2.2; obtain ⟨ts, m, c, r⟩ := hS.1.2.2.2 _ vz
        have h2 : (ω {z} {v, z} * gv {v, z})⁻¹ * (ω {z} (pk τ) * gt (pk τ)) ∈ H := by
          simpa [r (mem_insert_self v {z}), vτ] using
            hall ts (gQ ⟨m, c⟩) _ t3m (r (by simp)) (by simpa using σt)
        have vz2 := card_pair zv.symm; simp only [zp, ↓reduceIte]
        simpa [mul_assoc] using H.mul_mem (hgv _ zp _ (hps vz vz2.ge (by simpa)
          (noK_of σK _ (gQ ⟨vz, vz2⟩) (by simp))) (by simp)) h2
      · obtain ⟨tσ, σtσ⟩ := hpk hσ zp; simp only [zp, ↓reduceIte]
        simpa [(fQ tσ).2, vτ, mul_assoc] using
          hall _ (fQ tσ).1 _ t3m (by simpa using σtσ) (by simpa using σt)
    · by_cases h2 : #σ = 2
      · have ok := hgood σ (mem_sdiff.mpr ⟨gQ ⟨gQ ⟨σS, h2⟩, vσ⟩, σK⟩)
        by_cases σp : σ ∈ PS
        · simp only [σp, ↓reduceIte]; simpa [ev, vτ, mul_assoc] using ok _ (mem_filter.mpr
            ⟨(fQ (mem_sdiff.mp σp).1).2.2, by rw [card_insert_of_notMem vσ, h2]⟩)
            _ t3m (subset_insert v σ) σt
        · obtain ⟨tσ, σtσ⟩ := hpk hσ σp; simp only [σp, ↓reduceIte]
          simpa [ev, (fQ tσ).2, vτ, mul_assoc] using
            ok _ (fQ tσ).1 _ t3m σtσ σt
      · have σp : σ ∉ PS := fun p => τp (eq_of_subset_of_card_le hστ ((card_le_card τt).trans
          (by omega)) ▸ p)
        obtain ⟨tσ, σtσ⟩ := hpk hσ σp; simp only [σp, ↓reduceIte]
        rw [← eq_of_subset_of_card_le σtσ (by rw [(fQ (fQ tσ).1).2]; omega),
          ← eq_of_subset_of_card_le σt (by omega)]; simp [H.one_mem]

end Holonomy

section Holonomy

open Finset
private def w7 {V G : Type*} [Group G] (X : Finset (Finset V)) (H : Subgroup G)
    (g₁ g₂ : Finset V → G) : Prop := ∀ σ ∈ X, (g₁ σ)⁻¹ * g₂ σ ∈ H
private lemma uj {G : Type*} [Group G] {H : Subgroup G} {a b c : G}
    (h₁ : a⁻¹ * b ∈ H) (h₂ : b⁻¹ * c ∈ H) : a⁻¹ * c ∈ H := by
  simpa only [mul_assoc, mul_inv_cancel_left] using H.mul_mem h₁ h₂
private lemma fy {G : Type*} [Group G] {H : Subgroup G} {a b : G}
    (h : a⁻¹ * b ∈ H) : b⁻¹ * a ∈ H := by simpa using H.inv_mem h
private lemma d0 {G : Type*} [Group G] {H : Subgroup G} {a b c d w : G}
    (h₁ : a⁻¹ * w * c ∈ H) (hm : c⁻¹ * d ∈ H) (h₂ : b⁻¹ * w * d ∈ H) : a⁻¹ * b ∈ H := by
  convert H.mul_mem (H.mul_mem h₁ hm) (H.inv_mem h₂) using 1; group
private lemma w7.symm {V G : Type*} [Group G] {X : Finset (Finset V)} {H : Subgroup G}
    {g₁ g₂ : Finset V → G} (h : w7 X H g₁ g₂) : w7 X H g₂ g₁ :=
  fun σ m => fy (h σ m)
private lemma w7.trans {V G : Type*} [Group G] {X : Finset (Finset V)} {H : Subgroup G}
    {g₁ g₂ g₃ : Finset V → G} (h₁ : w7 X H g₁ g₂) (h₂ : w7 X H g₂ g₃) :
    w7 X H g₁ g₃ := fun σ m => uj (h₁ σ m) (h₂ σ m)
private lemma wq {V : Type*} {E : Finset (Finset V)} (hE : w5 2 E) :
    ∃ t, t ∈ q0 E 3 :=
  let ⟨s, hs⟩ := hE.2.1; let ⟨t, ht, h3, _⟩ := hE.2.2.2 s hs; ⟨t, gQ ⟨ht, h3⟩⟩
private lemma zx {V : Type*} {X : Finset (Finset V)} (h : y2 X) {s : Finset V}
    (hs : s ∈ X) {x : V} (hx : x ∈ s) : ({x} : Finset V) ∈ X :=
  h.2 s hs {x} (singleton_subset_iff.mpr hx) (singleton_nonempty x)
private lemma rz {α : Type*} {S : Finset α} {a : α} (hs : S ⊆ {a})
    (hne : S.Nonempty) : S = {a} :=
  let ⟨_, m⟩ := hne; sQ hs (singleton_subset_iff.mpr (mem_singleton.mp (hs m) ▸ m))

variable {V : Type*} [DecidableEq V]
private def z7 (C K : Finset (Finset V)) : Finset (Finset V) :=
  (q0 C 2 ∩ K).filter (· ∉ q4 3 C)
private def z8 (C₁ C₂ : Finset (Finset V)) : Finset (Finset V) :=
  q9 (q0 (q4 3 C₁) 3 \ q0 (C₁ ∩ C₂) 3)
private lemma n3 {X Y : Finset (Finset V)} (h : X ⊆ Y) (x : V) :
    y8 X x ⊆ y8 Y x :=
  fun _ s => let ⟨a, b, c⟩ := fQ s; gQ ⟨h a, b, h c⟩
private lemma w7.mono {G : Type*} [Group G] {X Y K : Finset (Finset V)} {H : Subgroup G}
    {g₁ g₂ : Finset V → G} (ha : w7 (Y \ K) H g₁ g₂) (h : X ⊆ Y) : w7 (X \ K) H g₁ g₂ :=
  fun σ m => ha σ (sdiff_subset_sdiff h Subset.rfl m)
private lemma c6 {X : Finset (Finset V)} {x : V} {s : Finset V} (hs : s ∈ X) (hx : x ∈ s)
    (hc : 2 ≤ s.card) : s ∈ y8 X x :=
  gQ ⟨hs, fun h => by simp [h] at hc, by rwa [insert_eq_of_mem hx]⟩
private lemma z9 {C K : Finset (Finset V)} {e : Finset V} :
    e ∈ z7 C K ↔ e ∈ C ∧ e.card = 2 ∧ e ∈ K ∧ e ∉ q4 3 C := by
  simp only [z7, q0, mem_filter, mem_inter, and_assoc]
private lemma w2 {D K : Finset (Finset V)} {e : Finset V} :
    e ∈ x8 D K ↔ e ∈ D ∧ e.card = 2 ∧ e ∈ K ∧ e ∉ q3 2 D := by
  simp only [x8, q0, mem_filter, mem_inter, and_assoc]
private lemma cz {d : ℕ} {C : Finset (Finset V)} {b : Finset V} (hb : b ∈ q3 d C) :
    b ∈ q4 d C := gQ ⟨(fQ hb).1, b, hb, Subset.rfl⟩
private lemma qk {d : ℕ} {C : Finset (Finset V)} {b : Finset V} (hb : b ∈ q4 d C)
    (hc : b.card = d) : b ∈ q3 d C :=
  let ⟨_, t, ht, s⟩ := fQ hb
  eq_of_subset_of_card_le s (by rw [(fQ ht).2.1, hc]) ▸ ht
private lemma gy {P : Finset (Finset V) → Prop}
    (hsimp : ∀ s : Finset V, s.card = 4 → y7 (s.powerset.erase ∅) → P (s.powerset.erase ∅))
    (hunion : ∀ {C₁ C₂}, IsHochsterConstructibleFaces 3 C₁ → IsHochsterConstructibleFaces 3 C₂ →
      IsHochsterConstructibleFaces 2 (C₁ ∩ C₂) → y7 (C₁ ∪ C₂) →
      y7 C₁ → y7 C₂ → P C₁ → P C₂ → P (C₁ ∪ C₂))
    {C : Finset (Finset V)} (hC : IsHochsterConstructibleFaces 3 C) (ha : y7 C) :
    P C := by
  suffices ∀ n {C : Finset (Finset V)}, IsHochsterConstructibleFaces n C → n = 3 →
      y7 C → P C from this 3 hC rfl ha
  intro n C hC; induction hC with
  | simplex s hs => rintro rfl ha; exact hsimp s hs ha
  | union_zero => intro; omega
  | @union_succ d C₁ C₂ h₁ h₂ h₁₂ ih₁ ih₂ =>
    intro hn ha; obtain rfl : d = 2 := by omega
    have a₁ := p5 ha (y4 h₁).1 subset_union_left
    have a₂ := p5 ha (y4 h₂).1 subset_union_right
    exact hunion h₁ h₂ h₁₂ ha a₁ a₂ (ih₁ rfl a₁) (ih₂ rfl a₂)
private lemma ux {D : Finset (Finset V)} (hD : w8 D) {w : V}
    (hw : ({w} : Finset V) ∈ q4 2 D) : ∃ b₁ b₂, b₁ ≠ b₂ ∧ b₁ ∈ q3 2 D ∧
      b₂ ∈ q3 2 D ∧ w ∈ b₁ ∧ w ∈ b₂ ∧ (q3 2 D).filter (w ∈ ·) = {b₁, b₂} := by
  obtain ⟨b₁, b₂, hne, hp⟩ := card_eq_two.mp (hD.2.2.2.2.2.2.2 w hw)
  have hm : ∀ b ∈ ({b₁, b₂} : Finset _), b ∈ q3 2 D ∧ w ∈ b := fun b hb => by
    rw [← hp, mem_filter] at hb; exact ⟨qk hb.1 hb.2.1, hb.2.2⟩
  obtain ⟨hb₁, w₁⟩ := hm b₁ (by simp); obtain ⟨hb₂, w₂⟩ := hm b₂ (by simp)
  refine ⟨b₁, b₂, hne, hb₁, hb₂, w₁, w₂, (eq_of_subset_of_card_le
    (by simp [insert_subset_iff, hb₁, hb₂, w₁, w₂]) (by
      rw [card_pair hne]; refine (card_le_card fun b hb => ?_).trans (hD.2.2.2.2.2.2.2 w hw).le
      rw [mem_filter] at hb ⊢; exact ⟨cz hb.1, (fQ hb.1).2.1, hb.2⟩)).symm⟩
private lemma oz {u v w : V} {K : Finset (Finset V)}
    (hK : K ⊆ triangleCycleFaces u v w) {s : Finset V} (hs : s ∈ K) : s.card ≤ 2 := by
  rcases by simpa only [triangleCycleFaces, mem_insert, mem_singleton] using hK hs with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    [simp; simp; simp; exact card_le_two; exact card_le_two; exact card_le_two]
private lemma f9 (a b c : V) : triangleCycleFaces a b c = triangleCycleFaces b c a := by
  ext s; simp only [triangleCycleFaces, mem_insert, mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
private lemma d4 (a b c : V) : triangleCycleFaces a b c = triangleCycleFaces a c b := by
  ext s; simp only [triangleCycleFaces, mem_insert, mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [pair_comm])
private lemma sx (a b c : V) : triangleCycleFaces a b c = triangleCycleFaces c b a := by
  rw [f9, f9, d4]
private lemma d5 {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    {e₁ e₂ : Finset V} (h1 : e₁ ∈ ({{u, v}, {v, w}, {w, u}} : Finset _))
    (h2 : e₂ ∈ ({{u, v}, {v, w}, {w, u}} : Finset _)) (hne : e₁ ≠ e₂) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      triangleCycleFaces u v w = triangleCycleFaces a b c ∧ e₁ = {a, b} ∧ e₂ = {b, c} := by
  have cp := @f9 V _; have cs := @d4 V _
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨u, v, w, huv, hvw, huw, rfl, rfl, rfl⟩
  · exact ⟨v, u, w, huv.symm, huw, hvw, (cp u v w).trans (cs v w u), pair_comm u v, pair_comm w u⟩
  · exact ⟨w, v, u, hvw.symm, huv.symm, huw.symm, sx u v w, pair_comm v w, pair_comm u v⟩
  · exact (hne rfl).elim
  · exact ⟨v, w, u, hvw, huw.symm, huv.symm, cp u v w, rfl, rfl⟩
  · exact ⟨w, u, v, huw.symm, huv, hvw.symm, (cp w u v).symm, rfl, rfl⟩
  · exact ⟨u, w, v, huw, hvw.symm, huv, cs u v w, pair_comm w u, pair_comm v w⟩
  · exact (hne rfl).elim
private lemma jz {s : Finset V} {a b : V} (c : V) (hne : s.Nonempty)
    (hs : s ⊆ {a, b}) : s ∈ triangleCycleFaces a b c := by
  rcases ssubset_or_eq_of_subset hs with hlt | rfl
  · have := hne.card_pos; have := (card_lt_card hlt).trans_le (card_le_two (a := a) (b := b))
    obtain ⟨x, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    rcases mem_insert.mp (hs (mem_singleton_self x)) with rfl | h <;> simp_all [triangleCycleFaces]
  · simp [triangleCycleFaces]
private structure w0 (C₁ C₂ : Finset (Finset V)) : Prop where
  diskD : w8 (C₁ ∩ C₂)
  disk₁ : w8 (z8 C₁ C₂)
  disk₂ : w8 (z8 C₂ C₁)
  bd₁ : q3 2 (z8 C₁ C₂) = q3 2 (C₁ ∩ C₂)
  bd₂ : q3 2 (z8 C₂ C₁) = q3 2 (C₁ ∩ C₂)
  inter₁ : (C₁ ∩ C₂) ∩ z8 C₁ C₂ = q4 2 (C₁ ∩ C₂)
  inter₂ : (C₁ ∩ C₂) ∩ z8 C₂ C₁ = q4 2 (C₁ ∩ C₂)
  inter₁₂ : z8 C₁ C₂ ∩ z8 C₂ C₁ = q4 2 (C₁ ∩ C₂)
  bdC₁ : q4 3 C₁ = (C₁ ∩ C₂) ∪ z8 C₁ C₂
  bdC₂ : q4 3 C₂ = (C₁ ∩ C₂) ∪ z8 C₂ C₁
  bdU : q4 3 (C₁ ∪ C₂) = z8 C₁ C₂ ∪ z8 C₂ C₁
  intU : ∀ K, z7 (C₁ ∪ C₂) K = z7 C₁ K ∪ x8 (C₁ ∩ C₂) K ∪ z7 C₂ K
private lemma w0.sub₁ {C₁ C₂ : Finset (Finset V)} (s : w0 C₁ C₂) :
    z8 C₁ C₂ ⊆ C₁ := fun _ h => (fQ (s.bdC₁ ▸ mem_union_right _ h)).1
private lemma w0.sub₂ {C₁ C₂ : Finset (Finset V)} (s : w0 C₁ C₂) :
    z8 C₂ C₁ ⊆ C₂ := fun _ h => (fQ (s.bdC₂ ▸ mem_union_right _ h)).1
private lemma w0.int₁ {C₁ C₂ K : Finset (Finset V)} (s : w0 C₁ C₂) :
    z7 C₁ K ⊆ z7 (C₁ ∪ C₂) K := s.intU K ▸ subset_union_left.trans subset_union_left
private lemma w0.intD {C₁ C₂ K : Finset (Finset V)} (s : w0 C₁ C₂) :
    x8 (C₁ ∩ C₂) K ⊆ z7 (C₁ ∪ C₂) K :=
  s.intU K ▸ subset_union_right.trans subset_union_left
private lemma w0.int₂ {C₁ C₂ K : Finset (Finset V)} (s : w0 C₁ C₂) :
    z7 C₂ K ⊆ z7 (C₁ ∪ C₂) K := s.intU K ▸ subset_union_right
private lemma w0.notMem₂ {C₁ C₂ K : Finset (Finset V)} (s : w0 C₁ C₂) {e : Finset V}
    (he : e ∈ z7 C₁ K) : e ∉ C₂ := fun m => (z9.mp he).2.2.2
  (s.bdC₁ ▸ mem_union_left _ (mem_inter.mpr ⟨(z9.mp he).1, m⟩))
private lemma w0.notMem₁ {C₁ C₂ K : Finset (Finset V)} (s : w0 C₁ C₂) {e : Finset V}
    (he : e ∈ z7 C₂ K) : e ∉ C₁ := fun m => (z9.mp he).2.2.2
  (s.bdC₂ ▸ mem_union_left _ (mem_inter.mpr ⟨m, (z9.mp he).1⟩))
private lemma w0.notMemD₁ {C₁ C₂ K : Finset (Finset V)} (s : w0 C₁ C₂) {e : Finset V}
    (he : e ∈ x8 (z8 C₁ C₂) K) : e ∉ C₁ ∩ C₂ := fun d =>
  let ⟨m, c, _, n⟩ := w2.mp he
  n (s.bd₁.symm ▸ qk (s.inter₁ ▸ mem_inter.mpr ⟨d, m⟩) c)
private lemma w0.notMem₁_of_D₂ {C₁ C₂ K : Finset (Finset V)} (s : w0 C₁ C₂)
    {e : Finset V} (he : e ∈ x8 (z8 C₂ C₁) K) : e ∉ C₁ := fun h1 =>
  let ⟨m, c, _, n⟩ := w2.mp he
  n (s.bd₂.symm ▸ qk (s.inter₂ ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h1, s.sub₂ m⟩, m⟩) c)
private lemma w0.bd₁₂ {C₁ C₂ : Finset (Finset V)} (s : w0 C₁ C₂) {x : Finset V}
    (hx : x ∈ q3 2 (C₁ ∩ C₂)) : x ∈ z8 C₁ C₂ ∧ x ∈ z8 C₂ C₁ :=
  mem_inter.mp (s.inter₁₂.symm ▸ cz hx)
private lemma w0.vert_bd {C₁ C₂ : Finset (Finset V)} (s : w0 C₁ C₂)
    (hU : IsHochsterConstructibleFaces 3 (C₁ ∪ C₂)) (ha : y7 (C₁ ∪ C₂)) {x : V}
    (hx : ({x} : Finset V) ∈ C₁ ∩ C₂) : ({x} : Finset V) ∈ q4 2 (C₁ ∩ C₂) :=
  (mem_union.mp (s.bdU ▸ (c5 hU ha).2 x (mem_union_left _ (mem_inter.mp hx).1))).elim
    (fun h => s.inter₁ ▸ mem_inter.mpr ⟨hx, h⟩) fun h => s.inter₂ ▸ mem_inter.mpr ⟨hx, h⟩
private lemma qz {C₁ C₂ : Finset (Finset V)}
    (h₁ : IsHochsterConstructibleFaces 3 C₁) (h₂ : IsHochsterConstructibleFaces 3 C₂)
    (h₁₂ : IsHochsterConstructibleFaces 2 (C₁ ∩ C₂)) (hamb : y7 (C₁ ∪ C₂)) :
    w0 C₁ C₂ := by
  set D := C₁ ∩ C₂; have p₁₂ := y4 h₁₂
  have p₁ := y4 h₁; have p₂ := y4 h₂
  have pC := y4 (.union_succ h₁ h₂ h₁₂)
  have a₁ := p5 hamb p₁.1 subset_union_left
  have a₂ := p5 hamb p₂.1 subset_union_right
  have S₁ := (c5 h₁ a₁).1
  have S₂ := (c5 h₂ a₂).1
  have dj4 : Disjoint (q0 C₁ 4) (q0 C₂ 4) := disjoint_left.mpr fun t a b => by
    rw [q0, mem_filter] at a b; have := p₁₂.2.2.1 t (mem_inter.mpr ⟨a.1, b.1⟩); omega
  have hD3 : q0 D 3 ⊆ q3 3 C₁ ∩ q3 3 C₂ := fun s hs => by
    rw [q0, mem_filter, mem_inter] at hs; obtain ⟨⟨s₁, s₂⟩, s3⟩ := hs
    have pos : ∀ {X}, w5 3 X → s ∈ X → 0 < (X.filter fun t => t.card = 4 ∧ s ⊆ t).card :=
      fun p m => let ⟨t, mt, c, u⟩ := p.2.2.2 s m; card_pos.mpr ⟨t, gQ ⟨mt, c, u⟩⟩
    have ht := hamb.2.1 s (gQ ⟨mem_union_left _ s₁, s3⟩)
    rw [filter_union, card_union_of_disjoint (disjoint_left.mpr fun _ a b => disjoint_left.mp dj4
      (gQ ⟨(fQ a).1, (fQ a).2.1⟩)
      (gQ ⟨(fQ b).1, (fQ b).2.1⟩))] at ht
    have eq1 : ∀ {a b : ℕ}, 0 < a → 0 < b → a + b ≤ 2 → a = 1 := by omega
    exact mem_inter.mpr ⟨gQ ⟨s₁, s3, eq1 (pos p₁ s₁) (pos p₂ s₂) ht⟩,
      gQ ⟨s₂, s3, eq1 (pos p₂ s₂) (pos p₁ s₁) (Nat.add_comm _ _ ▸ ht)⟩⟩
  have hfc : ∀ {X : Finset (Finset V)}, q0 (q4 3 X) 3 = q3 3 X :=
    ext fun _ => ⟨fun h => qk (fQ h).1 (fQ h).2,
      fun h => gQ ⟨cz h, (fQ h).2.1⟩⟩
  have cb : ∀ {X : Finset (Finset V)}, y7 X → q7 3 (q0 X 4) =
      q3 3 X := fun a => j6 a.1 (by omega) a.2.1
  have hbu : q3 3 (C₁ ∪ C₂) = symmDiff (q3 3 C₁) (q3 3 C₂) := by
    rw [← cb hamb, ← cb a₁, ← cb a₂, ← w9]; refine congrArg (q7 3) ?_
    rw [Finset.symmDiff_def, dj4.sdiff_eq_left, dj4.symm.sdiff_eq_left]; exact filter_union _ C₁ C₂
  have hne4 : ∀ {X}, w5 3 X → y7 X → q3 3 X ≠ ∅ := fun {X} hX aX h0 => by
    obtain ⟨s, hs⟩ := hX.2.1; obtain ⟨t, ht, h4, _⟩ := hX.2.2.2 s hs
    have tm : t ∈ q0 X 4 := gQ ⟨ht, h4⟩
    rw [aX.2.2.1 _ Subset.rfl (by rw [cb aX, h0])] at tm; exact notMem_empty t tm
  have hside : ∀ {X Y}, w5 3 X → y7 X → f5 (q4 3 X) → f5 (q4 3 Y) → D ⊆ X → q0 D 3 ⊆ q3 3 X →
      q0 D 3 ⊆ q3 3 Y → q3 3 (C₁ ∪ C₂) = symmDiff (q3 3 X) (q3 3 Y)
      → _ := fun {X Y} hX aX sX hY mX bX sY hu => bk sX h₁₂
    (fun s hs => let ⟨t, m, c, u⟩ := p₁₂.2.2.2 s hs
      gQ ⟨mX hs, t, bX (gQ ⟨m, c⟩), u⟩) fun eq =>
    (o0 hY.1.1 (by omega) (fun e h => (hY.2.2.1 e h).le)
      hY.2.1 (by rwa [hfc, ← hfc, ← eq]) (by
        rw [← cb aX, k8 2 (α := q0 X 4) fun _ h => (fQ h).2]; exact empty_subset _)).elim
      (hne4 hX aX) fun h => hne4 pC hamb (by rw [hfc] at h; rw [hu, h, symmDiff_self, bot_eq_empty])
  obtain ⟨hD, hD₁, bd₁, _, i₁, U₁⟩ := hside p₁ a₁ S₁ S₂ inter_subset_left
    (hD3.trans inter_subset_left) (hD3.trans inter_subset_right) hbu
  obtain ⟨_, hD₂, bd₂, _, i₂, U₂⟩ := hside p₂ a₂ S₂ S₁ inter_subset_right
    (hD3.trans inter_subset_right) (hD3.trans inter_subset_left) (hbu.trans (symmDiff_comm _ _))
  have e₂ : q9 (q0 (q4 3 C₂) 3 \ q0 D 3) = z8 C₂ C₁ := by
    rw [z8, inter_comm]
  rw [e₂] at hD₂ bd₂ i₂ U₂; have bdU : q4 3 (C₁ ∪ C₂) = z8 C₁ C₂ ∪ z8 C₂ C₁ := by
    have bdi : q3 3 C₁ ∩ q3 3 C₂ = q0 D 3 := sQ (fun _ h => by
      simp only [mem_inter, q3, q0, D, mem_filter] at h ⊢
      exact ⟨⟨h.1.1, h.2.1⟩, h.1.2.1⟩) hD3
    rw [uy pC.1, show q3 3 (C₁ ∪ C₂) = q0 (q4 3 C₁) 3 \ q0 D 3 ∪ q0 (q4 3 C₂) 3 \ q0 D 3 by
        rw [hfc, hfc, hbu, Finset.symmDiff_def, ← bdi]
        ext x; by_cases a : x ∈ q3 3 C₁ <;> by_cases b : x ∈ q3 3 C₂ <;> simp [a, b],
      ← e₂]; ext
    simp only [z8, q9, mem_biUnion, mem_union, or_and_right, exists_or, D]
  have s₁ : z8 C₁ C₂ ⊆ C₁ := fun _ h => (fQ (U₁ ▸ mem_union_right D h)).1
  have s₂ : z8 C₂ C₁ ⊆ C₂ := fun _ h => (fQ (U₂ ▸ mem_union_right D h)).1
  have i₁₂ := ext fun x => ⟨fun h => let ⟨a, b⟩ := mem_inter.mp h
      i₁ ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨s₁ a, s₂ b⟩, a⟩,
    fun h => mem_inter.mpr ⟨(mem_inter.mp (i₁.symm ▸ h)).2, (mem_inter.mp (i₂.symm ▸ h)).2⟩⟩
  refine ⟨hD, hD₁, hD₂, bd₁, bd₂, i₁, i₂, i₁₂, U₁, U₂, bdU, fun K => ext fun e => ?_⟩
  simp only [mem_union, z9, w2]; rw [bdU, U₁, U₂]
  simp only [mem_union, D, mem_inter]; refine ⟨fun ⟨eU, c, k, n⟩ => ?_, fun h => ?_⟩
  · by_cases m1 : e ∈ C₁ <;> by_cases m2 : e ∈ C₂
    · exact Or.inl (Or.inr ⟨⟨m1, m2⟩, c, k, fun d => n (Or.inl (mem_inter.mp (i₁₂.symm ▸ cz d)).1)⟩)
    · exact Or.inl (Or.inl ⟨m1, c, k, fun d => n (Or.inl (d.resolve_left (m2 ·.2)))⟩)
    · exact Or.inr ⟨m2, c, k, fun d => n (Or.inr (d.resolve_left (m1 ·.1)))⟩
    · exact (eU.elim m1 m2).elim
  · rcases h with (⟨m, c, k, n⟩ | ⟨m, c, k, n⟩) | ⟨m, c, k, n⟩
    exacts [⟨Or.inl m, c, k, fun d => n (d.elim Or.inr fun x => Or.inl ⟨m, s₂ x⟩)⟩,
      ⟨Or.inl m.1, c, k, fun d => n (qk (d.elim
        (i₁ ▸ mem_inter.mpr ⟨mem_inter.mpr m, ·⟩) (i₂ ▸ mem_inter.mpr ⟨mem_inter.mpr m, ·⟩)) c)⟩,
      ⟨Or.inr m, c, k, fun d => n (d.elim (fun x => Or.inl ⟨s₁ x, m⟩) Or.inr)⟩]
private lemma r5 {D comp : Finset (Finset V)} (hcs : comp ⊆ q0 D 3)
    {b : Finset V} (hb : b ∈ q3 2 D) : b ∈ q7 2 comp ↔ ∃ t ∈ comp, b ⊆ t := by
  refine ⟨fun h => let ⟨t, ht⟩ := card_pos.mp (x6.mp h).2.pos
    ⟨t, (fQ ht).1, (fQ ht).2⟩, fun ⟨t, tc, s⟩ =>
    x6.mpr ⟨(fQ hb).2.1, ?_⟩⟩
  obtain ⟨z, hz⟩ := card_eq_one.mp (fQ hb).2.2
  have eq : ∀ {r}, r ∈ comp → b ⊆ r → r = z := fun rc u =>
    let ⟨m, c⟩ := fQ (hcs rc); mem_singleton.mp (hz ▸ gQ ⟨m, c, u⟩)
  rw [show comp.filter (b ⊆ ·) = {t} from eq_singleton_iff_unique_mem.mpr ⟨gQ ⟨tc, s⟩,
    fun r hr => (eq (fQ hr).1 (fQ hr).2).trans (eq tc s).symm⟩]; simp

section Gauge

variable {G : Type*} [Group G] {ω : Finset V → Finset V → G} {H : Subgroup G}
private lemma InGauge.sub {X Y K : Finset (Finset V)} {g : Finset V → G}
    (hg : InGauge (Y \ K) ω H g) (h : X ⊆ Y) : InGauge (X \ K) ω H g :=
  u8 (sdiff_subset_sdiff h Subset.rfl) le_rfl hg
private lemma InGauge.subBot {X Y K : Finset (Finset V)} {g : Finset V → G}
    (hg : InGauge (Y \ K) ω ⊥ g) (h : X ⊆ Y) : InGauge (X \ K) ω H g :=
  u8 (sdiff_subset_sdiff h Subset.rfl) bot_le hg
private lemma IsFlatConnection.sub {X Y K : Finset (Finset V)}
    (hω : IsFlatConnection (Y \ K) ω) (h : X ⊆ Y) : IsFlatConnection (X \ K) ω :=
  kz (sdiff_subset_sdiff h Subset.rfl) hω
private def o6 (C K : Finset (Finset V)) (ω : Finset V → Finset V → G)
    (H : Subgroup G) (gBd : Finset V → G) : Prop :=
  ∃ g, InGauge (C \ K) ω H g ∧ w7 (q4 3 C \ K) H gBd g
private lemma gk {E K : Finset (Finset V)} (hE : w5 2 E)
    (hK3 : ∀ t ∈ q0 E 3, t ∉ K) {g₁ g₂ : Finset V → G} (hg₁ : InGauge (E \ K) ω H g₁)
    (hg₂ : InGauge (E \ K) ω H g₂) (ht : ∀ t ∈ q0 E 3, (g₁ t)⁻¹ * g₂ t ∈ H) :
    w7 (E \ K) H g₁ g₂ := fun σ hσ =>
  let ⟨t, m, h3, s⟩ := hE.2.2.2 σ (mem_sdiff.mp hσ).1
  let tm : t ∈ q0 E 3 := gQ ⟨m, h3⟩
  (u6 hg₁ hg₂ hσ (mem_sdiff.mpr ⟨m, hK3 t tm⟩) s).mpr (ht t tm)
private lemma yq {E K : Finset (Finset V)} (hE : w8 E)
    (hi0 : x8 E K = ∅) (hK3 : ∀ t ∈ q0 E 3, t ∉ K) {g₁ g₂ : Finset V → G}
    (hg₁ : InGauge (E \ K) ω H g₁) (hg₂ : InGauge (E \ K) ω H g₂) {t₀ : Finset V}
    (ht₀ : t₀ ∈ q0 E 3) (h0 : (g₁ t₀)⁻¹ * g₂ t₀ ∈ H) : w7 (E \ K) H g₁ g₂ :=
  gk hE.1 hK3 hg₁ hg₂ fun t tm => c8 hE.1.1 hg₁ hg₂ (by omega) (iq hE hi0 t₀ ht₀ t tm) hK3 h0
private lemma xk {B E K : Finset (Finset V)} (hE : w8 E) (hEB : E ⊆ B)
    (hi0 : x8 E K = ∅) (hK3 : ∀ t ∈ q0 E 3, t ∉ K) {g₀ g₁ : Finset V → G}
    (hg₁ : InGauge (E \ K) ω H g₁) (hg₀ : InGauge (B \ K) ω ⊥ g₀) :
    ∃ g, InGauge (B \ K) ω ⊥ g ∧ w7 (E \ K) H g₁ g :=
  let ⟨t₀, ht₀⟩ := wq hE.1; let hg := k1 hg₀ ((g₀ t₀)⁻¹ * g₁ t₀)
  ⟨_, hg, yq hE hi0 hK3 hg₁ (hg.subBot hEB) ht₀ (by simp [H.one_mem])⟩
private lemma s6 {B E K : Finset (Finset V)} (hE : w8 E) (hEB : E ⊆ B)
    {e₀ : Finset V} (hi1 : x8 E K = {e₀}) (hK3 : ∀ t ∈ q0 E 3, t ∉ K)
    {g₀ g₁ : Finset V → G} (hg₁ : InGauge (E \ K) ω ⊥ g₁) (hg₀ : InGauge (B \ K) ω ⊥ g₀) :
    ∃ (γ : G) (g : Finset V → G), InGauge (B \ K) ω ⊥ g ∧ w7 (E \ K) (Subgroup.zpowers γ) g₁ g := by
  obtain ⟨t₁, _, t₂, _, htwo⟩ := ir hE hi1
  have hg := k1 hg₀ ((g₀ t₁)⁻¹ * g₁ t₁)
  set γ := (g₁ t₂)⁻¹ * (g₀ t₂ * ((g₀ t₁)⁻¹ * g₁ t₁))
  have g1 : InGauge (E \ K) ω (Subgroup.zpowers γ) g₁ := hg₁.subBot Subset.rfl
  have g2 : InGauge (E \ K) ω (Subgroup.zpowers γ) _ := hg.subBot hEB
  exact ⟨γ, _, hg, gk hE.1 hK3 g1 g2 fun t tm => (htwo t tm).elim
    (fun p => c8 hE.1.1 g1 g2 (by omega) p hK3 (by simp))
    fun p => c8 hE.1.1 g1 g2 (by omega) p hK3 (Subgroup.mem_zpowers γ)⟩
private lemma bq {E X T : Finset (Finset V)} (hfs : y2 E)
    (hle : ∀ e ∈ q0 E 2, (E.filter fun t => t.card = 3 ∧ e ⊆ t).card ≤ 2)
    (hT : T ⊆ q0 E 3) {g₁ g₂ : Finset V → G} (hg₁ : InGauge X ω H g₁)
    (hg₂ : InGauge X ω H g₂) [DecidablePred fun z => (g₁ z)⁻¹ * g₂ z ∈ H] {e : Finset V}
    (he : e ∈ q7 2 (T.filter fun z => (g₁ z)⁻¹ * g₂ z ∈ H))
    (heT : ∀ r ∈ q0 E 3, e ⊆ r → r ∈ T ∧ r ∈ X) (heX : e ∈ X) : e ∈ q3 2 E := by
  have hcs := (filter_subset (fun z => (g₁ z)⁻¹ * g₂ z ∈ H) T).trans hT
  obtain ⟨eE, e1⟩ := (p8 hle hfs (by omega) hcs).mp he
  refine gQ ⟨(fQ eE).1, (fQ eE).2, by_contra fun ne => ?_⟩
  obtain ⟨ra, hra⟩ := card_pos.mp (e1 ▸ Nat.one_pos)
  obtain ⟨rb, h1, h2⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun r hr => let ⟨a, b⟩ := fQ (hcs (fQ hr).1)
      gQ ⟨a, b, (fQ hr).2⟩, fun h => ne (h ▸ e1)⟩)
  rw [mem_filter] at hra h1; have rbE : rb ∈ q0 E 3 := gQ ⟨h1.1, h1.2.1⟩
  exact h2 (gQ ⟨gQ ⟨(heT rb rbE h1.2.2).1, (u6 hg₁ hg₂ heX
    (heT rb rbE h1.2.2).2 h1.2.2).mp ((u6 hg₁ hg₂ heX
      (heT ra (hcs hra.1) hra.2).2 hra.2).mpr (fQ hra.1).2)⟩, h1.2.2⟩)
private lemma br {E K : Finset (Finset V)} (hE : w8 E)
    (hK3 : ∀ t ∈ q0 E 3, t ∉ K) {v w : V} (h1 : x8 E K = {{v, w}})
    {g₁ g₂ : Finset V → G} (hg₁ : InGauge (E \ K) ω H g₁) (hg₂ : InGauge (E \ K) ω H g₂)
    {t₀ : Finset V} (ht₀ : t₀ ∈ q0 E 3) (h0 : (g₁ t₀)⁻¹ * g₂ t₀ ∈ H)
    (hbd : ({w} : Finset V) ∈ q4 2 E → (∀ b ∈ q3 2 E, w ∈ b → b ∉ K) ∧
      ∀ b₁ ∈ q3 2 E, ∀ b₂ ∈ q3 2 E, w ∈ b₁ → w ∈ b₂ →
        (g₁ b₁)⁻¹ * g₂ b₁ ∈ H → (g₁ b₂)⁻¹ * g₂ b₂ ∈ H) : w7 (E \ K) H g₁ g₂ := by
  let _ := Classical.decPred fun z => (g₁ z)⁻¹ * g₂ z ∈ H
  set comp := (q0 E 3).filter fun z => (g₁ z)⁻¹ * g₂ z ∈ H
  have hsub : ∀ {e}, e ∈ q7 2 comp → e ∈ q3 2 E ∨ e = {v, w} := fun he => by
    obtain ⟨eE, _⟩ := (p8 hE.2.2.1 hE.1.1 (by omega) (filter_subset _ _)).mp he
    obtain ⟨eM, e2⟩ := fQ eE
    exact or_iff_not_imp_left.mpr fun nb => mem_singleton.mp (h1 ▸ w2.mpr ⟨eM, e2,
      by_contra fun nK => nb (bq hE.1.1 hE.2.2.1 Subset.rfl hg₁ hg₂ he
        (fun r hr _ => ⟨hr, mem_sdiff.mpr ⟨(fQ hr).1, hK3 r hr⟩⟩)
        (mem_sdiff.mpr ⟨eM, nK⟩)), nb⟩)
  have hall : comp = q0 E 3 := by_contra fun hne => by
    have hvw : ({v, w} : Finset V) ∈ q7 2 comp := by_contra fun hn =>
      (o0 hE.1.1 (by omega) hE.2.2.1 hE.2.1
        (filter_subset _ _) fun _ m => (hsub m).resolve_right (hn <| · ▸ m)).elim
        (fun h => notMem_empty t₀ (h ▸ gQ ⟨ht₀, h0⟩)) hne
    set S := ((q3 2 E).filter (w ∈ ·)).filter (· ∈ q7 2 comp)
    have hF : (q7 2 comp).filter (({w} : Finset V) ⊆ ·) = insert {v, w} S := ext fun e => by
      simp only [S, mem_filter, mem_insert, singleton_subset_iff]
      exact ⟨fun ⟨ec, we⟩ => (hsub ec).symm.imp id (⟨⟨·, we⟩, ec⟩),
        fun h => h.elim (fun e => ⟨e ▸ hvw, by simp [e]⟩) fun ⟨⟨_, we⟩, ec⟩ => ⟨ec, we⟩⟩
    have hc : S.card = 0 ∨ S.card = 2 := by
      by_cases hw : ({w} : Finset V) ∈ q4 2 E
      · obtain ⟨noK, imp⟩ := hbd hw
        obtain ⟨b₁, b₂, bne, hb₁, hb₂, w₁, w₂, hbp⟩ := ux hE hw
        have bX : ∀ {b}, b ∈ q3 2 E → w ∈ b → b ∈ E \ K :=
          fun hb wb => mem_sdiff.mpr ⟨(fQ hb).1, noK _ hb wb⟩
        have tX : ∀ {t}, t ∈ q0 E 3 → t ∈ E \ K :=
          fun ht => mem_sdiff.mpr ⟨(fQ ht).1, hK3 _ ht⟩
        have biff : ∀ {b}, b ∈ q3 2 E → w ∈ b → (b ∈ q7 2 comp ↔ (g₁ b)⁻¹ * g₂ b ∈ H) :=
          fun hb wb => (r5 (filter_subset _ _) hb).trans
            ⟨fun ⟨_, tc, s⟩ => let ⟨tE, ot⟩ := fQ tc
              (u6 hg₁ hg₂ (bX hb wb) (tX tE) s).mpr ot,
             fun ob => let ⟨t, ht, c3, s⟩ := hE.1.2.2.2 _ (fQ hb).1
              let tm := gQ ⟨ht, c3⟩
              ⟨t, gQ ⟨tm, (u6 hg₁ hg₂ (bX hb wb) (tX tm) s).mp ob⟩, s⟩⟩
        have e12 := (biff hb₁ w₁).trans ⟨imp _ hb₁ _ hb₂ w₁ w₂, imp _ hb₂ _ hb₁ w₂ w₁⟩ |>.trans
          (biff hb₂ w₂).symm
        dsimp only [S]; rw [hbp]; by_cases c1 : b₁ ∈ q7 2 comp
        · rw [filter_insert, if_pos c1, filter_singleton, if_pos (e12.mp c1)]
          exact Or.inr (card_pair bne)
        · rw [filter_insert, if_neg c1, filter_singleton, if_neg (mt e12.mpr c1)]; exact Or.inl rfl
      · exact Or.inl (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun b m =>
          let ⟨hb, wb⟩ := fQ (fQ m).1
          hw (gQ ⟨zx hE.1.1 (fQ hb).1 wb, b, hb,
            singleton_subset_iff.mpr wb⟩)))
    refine notMem_empty {w} (k8 1 (α := comp)
      (fun _ h => (fQ (fQ h).1).2) ▸ x6.mpr ⟨by simp, ?_⟩)
    rw [hF, card_insert_of_notMem fun m => (w2.mp
      (h1.symm ▸ mem_singleton_self _)).2.2.2 (fQ (fQ m).1).1]
    rcases hc with h | h <;> rw [h] <;> decide
  exact gk hE.1 hK3 hg₁ hg₂ fun t ht => by rw [← hall] at ht; exact (fQ ht).2
private lemma fj {D K : Finset (Finset V)} (hD : w8 D) {w : V}
    (hno : ∀ e ∈ q0 D 2, w ∈ e → e ∉ K) (hK3 : ∀ t ∈ q0 D 3, t ∉ K)
    {b₁ b₂ : Finset V} (hb₁ : b₁ ∈ q3 2 D) (hb₂ : b₂ ∈ q3 2 D) (w₁ : w ∈ b₁)
    (w₂ : w ∈ b₂) {g₁ g₂ : Finset V → G} (hg₁ : InGauge (y8 D w \ K) ω H g₁)
    (hg₂ : InGauge (y8 D w \ K) ω H g₂) (h1 : (g₁ b₁)⁻¹ * g₂ b₁ ∈ H) :
    (g₁ b₂)⁻¹ * g₂ b₂ ∈ H := by
  by_cases h12 : b₁ = b₂; · exact h12 ▸ h1
  have sX : ∀ {s}, s ∈ D → w ∈ s → (s.card = 2 ∨ s.card = 3) → s ∈ y8 D w \ K :=
    fun m ws hc => mem_sdiff.mpr ⟨c6 m ws (by omega),
      hc.elim (fun c => hno _ (gQ ⟨m, c⟩) ws) fun c => hK3 _ (gQ ⟨m, c⟩)⟩
  let _ := Classical.decPred fun z => (g₁ z)⁻¹ * g₂ z ∈ H
  set comp := ((q0 D 3).filter (w ∈ ·)).filter fun z => (g₁ z)⁻¹ * g₂ z ∈ H
  have hcs : comp ⊆ q0 D 3 := (filter_subset _ _).trans (filter_subset _ _)
  obtain ⟨t₁, ht₁, c₁, u₁⟩ := hD.1.2.2.2 b₁ (fQ hb₁).1
  have b₁c : b₁ ∈ q7 2 comp := (r5 hcs hb₁).mpr ⟨t₁, mem_filter.mpr
    ⟨gQ ⟨gQ ⟨ht₁, c₁⟩, u₁ w₁⟩, (u6 hg₁ hg₂
      (sX (fQ hb₁).1 w₁ (Or.inl (fQ hb₁).2.1)) (sX ht₁ (u₁ w₁) (Or.inr c₁))
      u₁).mp h1⟩, u₁⟩
  obtain ⟨a₁, a₂, ane, _, _, _, _, hap⟩ := ux hD (mem_filter.mpr
    ⟨zx hD.1.1 (fQ hb₁).1 w₁, b₁, hb₁, singleton_subset_iff.mpr w₁⟩)
  have hbp : (q3 2 D).filter (w ∈ ·) = {b₁, b₂} := (eq_of_subset_of_card_le
    (by simp [insert_subset_iff, hb₁, hb₂, w₁, w₂])
    (by rw [hap, card_pair h12, card_pair ane])).symm
  have b₂c : b₂ ∈ q7 2 comp := by_contra fun hn2 => notMem_empty {w} (k8 1
    (fun _ h => (fQ (hcs h)).2) ▸ x6.mpr ⟨card_singleton w, by
      rw [eq_singleton_iff_unique_mem.mpr ⟨gQ ⟨b₁c, singleton_subset_iff.mpr w₁⟩,
        fun e he => by
          obtain ⟨ec, we'⟩ := fQ he; have we := singleton_subset_iff.mp we'
          obtain ⟨eE, _⟩ := (p8 hD.2.2.1 hD.1.1 (by omega) hcs).mp ec
          have eb := bq hD.1.1 hD.2.2.1 (filter_subset _ _) hg₁ hg₂ ec
            (fun r hr er => ⟨gQ ⟨hr, er we⟩,
              sX (fQ hr).1 (er we) (Or.inr (fQ hr).2)⟩)
            (sX (fQ eE).1 we (Or.inl (fQ eE).2))
          exact (mem_insert.mp (hbp ▸ gQ ⟨eb, we⟩)).resolve_right
            fun h => hn2 (by rwa [mem_singleton.mp h] at ec)⟩]; simp⟩)
  obtain ⟨t₂, t₂c, u₂⟩ := (r5 hcs hb₂).mp b₂c
  obtain ⟨t₂D, t₂3⟩ := fQ (hcs t₂c)
  exact (u6 hg₁ hg₂ (sX (fQ hb₂).1 w₂ (Or.inl (fQ hb₂).2.1))
    (sX t₂D (u₂ w₂) (Or.inr t₂3)) u₂).mpr (fQ t₂c).2
private lemma jw {s : Finset V} (hs : s.card = 4) {u v w : V} {K : Finset (Finset V)}
    (hK : K ⊆ triangleCycleFaces u v w) (hω : IsFlatConnection (s.powerset.erase ∅ \ K) ω) :
    ∃ g, InGauge (s.powerset.erase ∅ \ K) ω ⊥ g := by
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (s \ {u, v, w}).card by
    have := card_sdiff_add_card_inter s {u, v, w}
    have := (card_le_card (inter_subset_right (s₁ := s))).trans
      ((card_insert_le u {v, w}).trans (Nat.succ_le_succ card_le_two)); omega)
  rw [mem_sdiff] at hz; refine ds hz.1 (fun t ht zt => hz.2 ?_) hω
  rcases by simpa only [triangleCycleFaces, mem_insert, mem_singleton] using hK ht with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_singleton.mp zt ▸ mem_insert_self _ _
  · exact mem_singleton.mp zt ▸ mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_insert_of_mem zt)
  · exact (mem_insert.mp zt).elim (· ▸ mem_insert_self _ _)
      fun h => mem_insert_of_mem (mem_singleton.mp h ▸ mem_insert_self _ _)
  · exact mem_insert_of_mem zt
  · exact (mem_insert.mp zt).elim
      (fun h => mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr h)))
      fun h => mem_singleton.mp h ▸ mem_insert_self _ _
private lemma n9 {C K : Finset (Finset V)} (hC : IsHochsterConstructibleFaces 3 C)
    (hamb : y7 C) {u v w : V} (hK : K ⊆ triangleCycleFaces u v w)
    (hm0 : z7 C K = ∅) (hω : IsFlatConnection (C \ K) ω) : ∃ g, InGauge (C \ K) ω ⊥ g := by
  refine gy (P := fun C => z7 C K = ∅ → IsFlatConnection (C \ K) ω →
    ∃ g, InGauge (C \ K) ω ⊥ g) (fun s hs _ _ => jw hs hK) ?_ hC hamb hm0 hω
  intro C₁ C₂ h₁ h₂ h₁₂ hamb _ _ ih₁ ih₂ hm0 hω; have sp := qz h₁ h₂ h₁₂ hamb
  obtain ⟨g₁, hg₁⟩ := ih₁ (subset_empty.mp (hm0 ▸ sp.int₁)) (hω.sub subset_union_left)
  obtain ⟨g₂, hg₂⟩ := ih₂ (subset_empty.mp (hm0 ▸ sp.int₂)) (hω.sub subset_union_right)
  obtain ⟨g₂', hg₂', ha⟩ := xk sp.diskD inter_subset_right (subset_empty.mp (hm0 ▸ sp.intD))
    (fun _ h => o9 hK (fQ h).2) (hg₁.sub inter_subset_left) hg₂
  exact ⟨_, k3 (y4 h₁).1 (y4 h₂).1 hg₁ hg₂' ha⟩
private lemma rq {C K : Finset (Finset V)}
    (hC : IsHochsterConstructibleFaces 3 C) (hamb : y7 C) {u v w : V}
    (hK : K ⊆ triangleCycleFaces u v w) (hm1 : (z7 C K).card ≤ 1)
    (hω : IsFlatConnection (C \ K) ω) : IsGaugeCyclic (C \ K) ω := by
  have hK3 : ∀ {E}, ∀ t ∈ q0 E 3, t ∉ K := fun _ h => o9 hK (fQ h).2
  refine gy (P := fun C => (z7 C K).card ≤ 1 → IsFlatConnection (C \ K) ω →
    IsGaugeCyclic (C \ K) ω) (fun s hs _ _ hω =>
      let ⟨g, hg⟩ := jw hs hK hω; ⟨1, g, hg.subBot Subset.rfl⟩) ?_ hC hamb hm1 hω
  intro C₁ C₂ h₁ h₂ h₁₂ hamb ha₁ ha₂ ih₁ ih₂ hm1 hω
  rcases eq_empty_or_nonempty (z7 (C₁ ∪ C₂) K) with hm0 | hne
  · obtain ⟨g, hg⟩ := n9 (.union_succ h₁ h₂ h₁₂) hamb hK hm0 hω
    exact ⟨1, g, hg.subBot Subset.rfl⟩
  obtain ⟨e₀, he₀⟩ := card_eq_one.mp (hm1.antisymm (card_pos.mpr hne))
  have sp := qz h₁ h₂ h₁₂ hamb
  have bot : ∀ {X}, IsHochsterConstructibleFaces 3 X → y7 X → X ⊆ C₁ ∪ C₂ →
      z7 X K ⊆ {e₀} → e₀ ∉ z7 X K → ∃ g, InGauge (X \ K) ω ⊥ g := fun hX aX sX s0 n =>
    n9 hX aX hK (eq_empty_iff_forall_notMem.mpr fun _ m =>
      n (mem_singleton.mp (s0 m) ▸ m)) (hω.sub sX)
  have hside : ∀ {A B}, y2 A → w8 (A ∩ B) → IsGaugeCyclic (A \ K) ω →
      (∃ g, InGauge (B \ K) ω ⊥ g) → e₀ ∉ B → x8 (A ∩ B) K ⊆ {e₀} → y2 B →
      IsGaugeCyclic ((A ∪ B) \ K) ω := fun hA hD ⟨γ, gA, hgA⟩ ⟨g0, hg0⟩ nB sD hB =>
    let ⟨gB, hgB, ha⟩ := xk hD inter_subset_right (eq_empty_iff_forall_notMem.mpr
      fun _ m => nB (mem_singleton.mp (sD m) ▸ (mem_inter.mp (w2.mp m).1).2)) hK3
      (hgA.sub inter_subset_left) hg0
    ⟨γ, _, k3 hA hB hgA (hgB.subBot Subset.rfl) ha⟩
  have p1 := (y4 h₁).1; have p2 := (y4 h₂).1
  have s1 := he₀ ▸ sp.int₁; have s2 := he₀ ▸ sp.int₂; have sD := he₀ ▸ sp.intD
  have m0 : e₀ ∈ z7 (C₁ ∪ C₂) K := he₀.symm ▸ mem_singleton_self e₀
  rw [sp.intU K, mem_union, mem_union] at m0; rcases m0 with (m1 | dE) | m2
  · exact hside p1 sp.diskD (ih₁ ((card_le_card s1).trans (by simp)) (hω.sub subset_union_left))
      (bot h₂ ha₂ subset_union_right s2 fun m => sp.notMem₂ m1 (z9.mp m).1)
      (sp.notMem₂ m1) sD p2
  · obtain ⟨d1, d2⟩ := mem_inter.mp (w2.mp dE).1
    obtain ⟨g₁, hg₁⟩ := bot h₁ ha₁ subset_union_left s1 (sp.notMem₂ · d2)
    obtain ⟨g₂, hg₂⟩ := bot h₂ ha₂ subset_union_right s2 (sp.notMem₁ · d1)
    obtain ⟨γ, g₂', hg₂', ha⟩ := s6 sp.diskD inter_subset_right
      (rz sD ⟨e₀, dE⟩) hK3 (hg₁.sub inter_subset_left) hg₂
    exact ⟨γ, _, k3 p1 p2 (hg₁.subBot Subset.rfl) (hg₂'.subBot Subset.rfl) ha⟩
  · rw [union_comm]; exact hside p2 (inter_comm C₁ C₂ ▸ sp.diskD)
      (ih₂ ((card_le_card s2).trans (by simp)) (hω.sub subset_union_right))
      (bot h₁ ha₁ subset_union_left s1 fun m => sp.notMem₁ m2 (z9.mp m).1)
      (sp.notMem₁ m2) (inter_comm C₁ C₂ ▸ sD) p1
private lemma d6 {C K : Finset (Finset V)} (hfs : y2 C) {c : V}
    (hins : ∀ τ ∈ y0 C c, insert c τ ∈ C \ K) (hω : IsFlatConnection (C \ K) ω)
    (hsol : IsFlatConnection (y0 C c) (fun σ τ => ω (insert c σ) (insert c τ)) →
      ∃ gL, InGauge (y0 C c) (fun σ τ => ω (insert c σ) (insert c τ)) ⊥ gL) :
    ∃ g, InGauge (y8 C c \ K) ω ⊥ g := by
  obtain ⟨gL, hgL⟩ := hsol ⟨fun _ h => hω.1 _ (hins _ h), fun _ a _ b _ d x y => hω.2 _ (hins _ a)
    _ (hins _ b) _ (hins _ d) (insert_subset_insert c x) (insert_subset_insert c y)⟩
  have ie : ∀ ρ : Finset V, insert c (ρ.erase c) = insert c ρ := fun _ => by
    ext z; by_cases z = c <;> simp_all
  have er : ∀ {ρ}, ρ ∈ y8 C c → ρ.erase c ∈ y0 C c := fun hρ =>
    let ⟨hC, ne, hi⟩ := fQ hρ; (y3 hfs).mpr ⟨notMem_erase c _,
      nonempty_of_ne_empty fun h0 => ne (eq_singleton_iff_nonempty_unique_mem.mpr ⟨hfs.1 _ hC,
        fun z m => by_contra fun h => notMem_empty z (h0 ▸ mem_erase.mpr ⟨h, m⟩)⟩),
      (ie _).symm ▸ hi⟩
  refine ⟨fun σ => ω σ (insert c σ) * gL (σ.erase c), fun σ hσ τ hτ s => ?_⟩
  rw [mem_sdiff] at hσ hτ; have iσ := ie σ ▸ hins _ (er hσ.1); have iτ := ie τ ▸ hins _ (er hτ.1)
  have σX := mem_sdiff.mpr ⟨(fQ hσ.1).1, hσ.2⟩
  have e1 := hω.2 σ σX _ iσ _ iτ (subset_insert c σ) (insert_subset_insert c s)
  have e2 := hω.2 σ σX τ (mem_sdiff.mpr ⟨(fQ hτ.1).1, hτ.2⟩) _ iτ s (subset_insert c τ)
  have hL := bl hgL (er hσ.1) (er hτ.1) (erase_subset_erase c s); simp only [ie] at hL
  rw [Subgroup.mem_bot, show ω σ τ = ω σ (insert c σ) * ω (insert c σ) (insert c τ) *
    (ω τ (insert c τ))⁻¹ by rw [e1, ← e2]; group, hL]; group
private lemma s5 {C K : Finset (Finset V)}
    (hC : IsHochsterConstructibleFaces 3 C) {c : V} (hc : ({c} : Finset V) ∈ C)
    (hno : ∀ e ∈ q0 C 2, c ∈ e → e ∉ K) (hKle : ∀ s ∈ K, s.card ≤ 2)
    (hω : IsFlatConnection (C \ K) ω) : ∃ g, InGauge (y8 C c \ K) ω ⊥ g :=
  have hfs := (y4 hC).1
  d6 hfs (fun τ hτ => let ⟨h1, h2, h3⟩ := (y3 hfs).mp hτ
    mem_sdiff.mpr ⟨h3, fun m => hno _ (gQ ⟨h3, by
      have := h2.card_pos; have := hKle _ m; rw [card_insert_of_notMem h1] at *; omega⟩)
      (mem_insert_self c τ) m⟩) hω (il (xw hC hc))
private lemma d7 {D E K : Finset (Finset V)} (hD : w8 D) (hE : y2 E)
    (hint : D ∩ E = q4 2 D) {x : V} (hno : ∀ b ∈ q3 2 D, x ∈ b → b ∉ K)
    {gE gD : Finset V → G} (hgE : InGauge (y8 E x \ K) ω H gE)
    (hgD : InGauge (y8 D x \ K) ω H gD)
    (hbd : ∀ b ∈ q3 2 D, x ∈ b → (gE b)⁻¹ * gD b ∈ H) :
    InGauge (y8 (D ∪ E) x \ K) ω H (fun σ => if σ ∈ y8 E x then gE σ else gD σ) := by
  intro σ hσ τ hτ s; rw [mem_sdiff] at hσ hτ
  have ne : ∀ {ρ}, ρ ∈ D ∪ E → ρ.Nonempty := fun h => (mem_union.mp h).elim (hD.1.1.1 _) (hE.1 _)
  have dn : ∀ {A}, y2 A → τ ∈ y8 A x → σ ∈ y8 A x := fun hA h =>
    let ⟨m, _, i⟩ := fQ h
    gQ ⟨hA.2 τ m σ s (ne (fQ hσ.1).1), (fQ hσ.1).2.1,
      hA.2 _ i _ (insert_subset_insert x s) (insert_nonempty x σ)⟩
  by_cases τE : τ ∈ y8 E x
  · have σE := dn hE τE; simp only [σE, τE, if_true]
    exact hgE σ (mem_sdiff.mpr ⟨σE, hσ.2⟩) τ (mem_sdiff.mpr ⟨τE, hτ.2⟩) s
  obtain ⟨τU, τne, τi⟩ := fQ hτ.1
  have iD := (mem_union.mp τi).resolve_right
    fun h => τE (gQ ⟨hE.2 _ h τ (subset_insert x τ) (ne τU), τne, h⟩)
  have τD : τ ∈ y8 D x := gQ ⟨hD.1.1.2 _ iD τ (subset_insert x τ) (ne τU), τne, iD⟩
  have σD := dn hD.1.1 τD
  have hd := hgD σ (mem_sdiff.mpr ⟨σD, hσ.2⟩) τ (mem_sdiff.mpr ⟨τD, hτ.2⟩) s
  by_cases σE : σ ∈ y8 E x
  · simp only [σE, τE, if_true, if_false]; set b := insert x σ
    have ib : b ∈ q4 2 D := hint ▸ mem_inter.mpr ⟨(fQ σD).2.2, (fQ σE).2.2⟩
    have b2 : b.card = 2 := by_contra fun hn => by
      have : b.card ≤ 2 := hD.2.2.2.2.2.1.2.2.1 b ib
      have : 0 < b.card := (insert_nonempty x σ).card_pos
      obtain ⟨y, hy⟩ := card_eq_one.mp (show b.card = 1 by omega)
      have my : ∀ {z}, z ∈ b → z = y := fun h => mem_singleton.mp (hy ▸ h)
      exact (fQ σD).2.1 (eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨ne (fQ hσ.1).1, fun z m => (my (mem_insert_of_mem m)).trans
          (my (mem_insert_self x σ)).symm⟩)
    have bf := qk ib b2; have xi := mem_insert_self x σ; have bn := hno b bf xi
    rw [mul_assoc] at hd ⊢
    exact uj (d0 (hgE σ (mem_sdiff.mpr ⟨σE, hσ.2⟩) b (mem_sdiff.mpr
      ⟨c6 (fQ σE).2.2 xi (by omega), bn⟩) (subset_insert x σ)) (hbd b bf xi)
      (hgD σ (mem_sdiff.mpr ⟨σD, hσ.2⟩) b (mem_sdiff.mpr ⟨c6 (fQ σD).2.2 xi
        (by omega), bn⟩) (subset_insert x σ))) hd
  · simp only [σE, τE, if_false]; exact hd
private lemma jx {A B K : Finset (Finset V)} (hA : IsHochsterConstructibleFaces 3 A)
    (hB : IsHochsterConstructibleFaces 3 B) (hAB : IsHochsterConstructibleFaces 2 (A ∩ B))
    (hamb : y7 (A ∪ B)) {gBd gB : Finset V → G}
    (hgBd : InGauge (q4 3 (A ∪ B) \ K) ω H gBd) (hgB : InGauge (B \ K) ω H gB)
    (hmDB : w7 (z8 B A \ K) H gBd gB)
    (hextA : ∀ {gABd}, InGauge (q4 3 A \ K) ω H gABd → o6 A K ω H gABd) :
    o6 (A ∪ B) K ω H gBd := by
  have sp := qz hA hB hAB hamb
  have to₂ : ∀ {σ}, σ ∈ A ∩ B → σ ∈ z8 A B → σ ∈ z8 B A := fun d h =>
    (mem_inter.mp (sp.inter₁₂.symm ▸ sp.inter₁ ▸ mem_inter.mpr ⟨d, h⟩)).2
  set gABd : Finset V → G := fun σ => if σ ∈ z8 A B then gBd σ else gB σ
  obtain ⟨gA, hgA, hbdA⟩ := hextA (gABd := gABd) (sp.bdC₁ ▸ union_comm (z8 A B) _ ▸
    k3 sp.disk₁.1.1 sp.diskD.1.1 (hgBd.sub (sp.bdU ▸ subset_union_left))
      (hgB.sub inter_subset_right) fun σ h => let ⟨i, k⟩ := mem_sdiff.mp h
        hmDB σ (mem_sdiff.mpr ⟨to₂ (mem_inter.mp i).2 (mem_inter.mp i).1, k⟩))
  refine ⟨_, k3 (y4 hA).1 (y4 hB).1 hgA hgB (fun σ h => ?_), fun σ h => ?_⟩
  · obtain ⟨d, k⟩ := mem_sdiff.mp h
    have ha := fy (hbdA σ (mem_sdiff.mpr ⟨sp.bdC₁ ▸ mem_union_left _ d, k⟩))
    by_cases h1 : σ ∈ z8 A B
    · simp only [gABd, h1, if_true] at ha
      exact uj ha (hmDB σ (mem_sdiff.mpr ⟨to₂ d h1, k⟩))
    · simpa only [gABd, h1, if_false] using ha
  · obtain ⟨hU, k⟩ := mem_sdiff.mp h; by_cases σA : σ ∈ A
    · have h1 := (mem_union.mp (sp.bdU ▸ hU)).elim id fun h2 => (mem_inter.mp
        (sp.inter₁₂.symm ▸ sp.inter₂ ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨σA, sp.sub₂ h2⟩, h2⟩)).1
      simpa only [gABd, σA, h1, if_true] using
        hbdA σ (mem_sdiff.mpr ⟨sp.bdC₁ ▸ mem_union_right _ h1, k⟩)
    · simpa only [σA, if_false] using
        hmDB σ (mem_sdiff.mpr ⟨(mem_union.mp (sp.bdU ▸ hU)).resolve_left (σA <| sp.sub₁ ·), k⟩)
private def j4 (u v w : V) : Finset (Finset V) := {{u}, {v}, {w}, {u, v}, {v, w}}
private lemma vk {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    {K : Finset (Finset V)} (hK : K ⊆ j4 u v w) :
    K ⊆ triangleCycleFaces u v w ∧ ({w, u} : Finset V) ∉ K ∧
      ∀ e ∈ K, e.card = 2 → e = {u, v} ∨ e = {v, w} := by
  have hKe : ∀ e ∈ K, e.card = 2 → e = {u, v} ∨ e = {v, w} := fun e he h2 => by
    rcases by simpa only [j4, mem_insert, mem_singleton] using hK he with
      rfl | rfl | rfl | rfl | rfl <;> simp at h2 ⊢
  refine ⟨hK.trans fun s hs => by
      rcases by simpa only [j4, mem_insert, mem_singleton] using hs with
        rfl | rfl | rfl | rfl | rfl <;> simp [triangleCycleFaces],
    fun h => (hKe _ h (card_pair huw.symm)).elim
      (fun e => by have : w ∈ ({u, v} : Finset V) := e ▸ mem_insert_self w _
                   simp [huw.symm, hvw.symm] at this)
      fun e => by have : u ∈ ({v, w} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self u)
                  simp [huv, huw] at this, hKe⟩
private lemma d8 {C K : Finset (Finset V)} (hC : IsHochsterConstructibleFaces 3 C)
    (hamb : y7 C) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hK : K ⊆ j4 u v w) (hbot : ∃ g, InGauge (C \ K) ω ⊥ g)
    {gBd : Finset V → G} (hgBd : InGauge (q4 3 C \ K) ω H gBd) :
    o6 C K ω H gBd := by
  obtain ⟨hKc, hwu, _⟩ := vk huv hvw huw hK; obtain ⟨g₀, hg₀⟩ := hbot
  have hS := (c5 hC hamb).1
  have hK3 : ∀ t ∈ q0 (q4 3 C) 3, t ∉ K := fun _ h => o9 hKc (fQ h).2
  obtain ⟨t₀, ht₀⟩ := wq hS.1
  have hg : InGauge (C \ K) ω H _ := (k1 hg₀ ((g₀ t₀)⁻¹ * gBd t₀)).subBot Subset.rfl
  have hgS := hg.sub (show q4 3 C ⊆ C from filter_subset _ C)
  let _ := Classical.decPred fun z => (gBd z)⁻¹ * (g₀ z * ((g₀ t₀)⁻¹ * gBd t₀)) ∈ H
  set comp := (q0 (q4 3 C) 3).filter fun z => (gBd z)⁻¹ * (g₀ z * ((g₀ t₀)⁻¹ * gBd t₀)) ∈ H
  have hle : ∀ r ∈ q0 (q4 3 C) 2,
      ((q4 3 C).filter fun t => t.card = 3 ∧ r ⊆ t).card ≤ 2 := fun r h => (hS.2.2.1 r h).le
  have hcb : ∀ e ∈ q7 2 comp, e ∈ K ∧ e.card = 2 := fun e he => by
    obtain ⟨eE, _⟩ := (p8 hle hS.1.1 (by omega) (filter_subset _ _)).mp he
    refine ⟨by_contra fun nK => by
      have b := bq hS.1.1 hle Subset.rfl hgBd hgS he
        (fun r hr _ => ⟨hr, mem_sdiff.mpr ⟨(fQ hr).1, hK3 r hr⟩⟩)
        (mem_sdiff.mpr ⟨(fQ eE).1, nK⟩)
      exact absurd (hS.2.2.1 e eE) (by rw [(fQ b).2.2]; decide), (fQ eE).2⟩
  have h0 := (dt huv hvw huw (fun e h => f4 (hKc (hcb e h).1) (hcb e h).2)
    (k8 1 fun _ h => (fQ (fQ h).1).2)).resolve_right
    fun ha => hwu (hcb _ (ha.symm ▸ by simp)).1
  rcases o0 hS.1.1 (by omega) hle hS.2.1
    (filter_subset _ _) (h0.symm ▸ empty_subset _) with e | hall
  · exact (notMem_empty t₀ (e ▸ gQ ⟨ht₀, by simp [H.one_mem]⟩)).elim
  · exact ⟨_, hg, gk hS.1 hK3 hgBd hgS fun t ht => by
      rw [← hall] at ht; exact (fQ ht).2⟩
private lemma d9 {A B K : Finset (Finset V)} (hA : IsHochsterConstructibleFaces 3 A)
    (hB : IsHochsterConstructibleFaces 3 B) (hAB : IsHochsterConstructibleFaces 2 (A ∩ B))
    (haAB : y7 (A ∪ B)) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hK : K ⊆ j4 a b c) (hnbd : ({a, b} : Finset V) ∉ q4 3 (A ∪ B))
    (hmB0 : z7 B K = ∅) {gBd : Finset V → G} (hω : IsFlatConnection ((A ∪ B) \ K) ω)
    (hgBd : InGauge (q4 3 (A ∪ B) \ K) ω H gBd)
    (ihA : ∀ {gA}, IsFlatConnection (A \ K) ω → InGauge (q4 3 A \ K) ω H gA →
      o6 A K ω H gA) : o6 (A ∪ B) K ω H gBd := by
  obtain ⟨hKc, _, hKe⟩ := vk hab hbc hac hK; have sp := qz hA hB hAB haAB
  have hK3 : ∀ {E}, ∀ t ∈ q0 E 3, t ∉ K := fun _ h => o9 hKc (fQ h).2
  obtain ⟨gB0, hgB0⟩ := n9 hB (p5 haAB (y4 hB).1 subset_union_right) hKc hmB0
    (hω.sub subset_union_right)
  obtain ⟨tb, htb⟩ := wq sp.disk₂.1
  have hgB := k1 hgB0 ((gB0 tb)⁻¹ * gBd tb)
  have g1 := hgBd.sub (sp.bdU ▸ subset_union_right)
  have g2 : InGauge (z8 B A \ K) ω H _ := hgB.subBot sp.sub₂
  refine jx hA hB hAB haAB hgBd (hgB.subBot Subset.rfl) ?_ (ihA (hω.sub subset_union_left))
  have hs : x8 (z8 B A) K ⊆ {{b, c}} := fun e he =>
    (hKe e (w2.mp he).2.2.1 (w2.mp he).2.1).elim (fun h =>
      (hnbd (h ▸ sp.bdU ▸ mem_union_right _ (w2.mp he).1)).elim) mem_singleton.mpr
  rcases eq_empty_or_nonempty (x8 (z8 B A) K) with hi0 | hne
  · exact yq sp.disk₂ hi0 hK3 g1 g2 htb (by simp [H.one_mem])
  have hbc1 := rz hs hne
  have nA := sp.notMem₁_of_D₂ (hbc1.symm ▸ mem_singleton_self _)
  have noA : ∀ {E}, E ⊆ A → ∀ d ∈ q0 E 2, c ∈ d → d ∉ K := fun hEA d hd cd dK =>
    (hKe d dK (fQ hd).2).elim (fun h => by simp [h, hac.symm, hbc.symm] at cd)
      fun h => nA (h ▸ hEA (fQ hd).1)
  refine br sp.disk₂ hK3 hbc1 g1 g2 htb (by simp [H.one_mem]) fun _ =>
    ⟨fun d hd => noA inter_subset_left d (gQ ⟨(fQ (sp.bd₂ ▸ hd)).1,
      (fQ hd).2.1⟩), fun b₁ hb₁ b₂ hb₂ c₁ c₂ h1 => ?_⟩
  have b₁D := sp.bd₂ ▸ hb₁; have b₂D := sp.bd₂ ▸ hb₂
  obtain ⟨g0, hg0⟩ := s5 hA (zx (y4 hA).1
    (mem_inter.mp (fQ b₁D).1).1 c₁) (noA Subset.rfl)
    (fun _ => oz hKc) (hω.sub subset_union_left)
  have gAc := k1 hg0 ((g0 b₁)⁻¹ * (gB0 b₁ * ((gB0 tb)⁻¹ * gBd tb)))
  rw [eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (fj sp.diskD
    (noA inter_subset_left) hK3 b₁D b₂D c₁ c₂ (hgB.sub ((filter_subset _ _).trans
      inter_subset_right)) (gAc.sub (n3 inter_subset_left c)) (by simp)))]
  exact fj sp.disk₁ (noA sp.sub₁) hK3 (sp.bd₁.symm ▸ b₁D) (sp.bd₁.symm ▸ b₂D)
    c₁ c₂ (hgBd.sub ((filter_subset _ _).trans (sp.bdU ▸ subset_union_left)))
    (gAc.subBot (n3 sp.sub₁ c)) (by simpa using h1)
private lemma bu {B K : Finset (Finset V)} (hB : IsHochsterConstructibleFaces 3 B)
    (haB : y7 B) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : ({a} : Finset V) ∈ K) (hb : ({b} : Finset V) ∈ K) (hc : ({c} : Finset V) ∈ K)
    (hK : K ⊆ triangleCycleFaces a b c) (hbSB : ({b} : Finset V) ∈ q4 3 B)
    (hab_n : ({a, b} : Finset V) ∈ K → ({a, b} : Finset V) ∉ B)
    (hbc_n : ({b, c} : Finset V) ∉ q4 3 B) (hca_n : ({c, a} : Finset V) ∉ z7 B K)
    {gv : Finset V → G} (hωB : IsFlatConnection (B \ K) ω)
    (hgv : InGauge (y8 (q4 3 B) b \ K) ω H gv) :
    ∃ gSB, InGauge (q4 3 B \ K) ω H gSB ∧ ∀ σ ∈ y8 (q4 3 B) b \ K, gSB σ = gv σ := by
  set S := q4 3 B; have hSB := (c5 hB haB).1
  set K₀ : Finset (Finset V) := {{b}, {c}, {a}}
  have go : ∀ (K' : Finset (Finset V)), ({b} : Finset V) ∈ K' → K' ⊆ K → K₀ ⊆ K' →
      (({c, a} : Finset V) ∈ K → ({c, a} : Finset V) ∈ S → ({c, a} : Finset V) ∈ K') →
      ((K' ⊆ {{b}, {c}, {a}} ∧ (({a} : Finset V) ∈ S →
          ∃ ga, InGauge (S.filter fun s => a ∈ s ∧ 2 ≤ s.card) ω ⊥ ga)) ∨
        (K' = {{b}, {c}, {a}, {a, c}} ∧ ({a, c} : Finset V) ∈ S)) →
      ∃ g, InGauge (S \ K) ω H g ∧ ∀ σ ∈ y8 S b \ K, g σ = gv σ :=
    fun K' bK' s1 s2 hca hcase => by
      have sub : S \ K' ⊆ S \ K := fun s hs => by
        obtain ⟨bd, hn⟩ := mem_sdiff.mp hs; refine mem_sdiff.mpr ⟨bd, fun m => hn ?_⟩
        have hm := hK m; simp only [triangleCycleFaces, mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [s2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))),
          s2 (mem_insert_self _ _), s2 (mem_insert_of_mem (mem_insert_self _ _)),
          (hab_n m (fQ bd).1).elim, (hbc_n bd).elim, hca m bd]
      obtain ⟨g, h1, h2⟩ := iy hSB hbc hab.symm hac.symm hbSB bK'
        (kz (sub.trans (sdiff_subset_sdiff (show S ⊆ B from filter_subset _ B)
          Subset.rfl)) hωB) (u8 (fun s hs => let ⟨p, k⟩ := mem_sdiff.mp hs
            mem_sdiff.mpr ⟨p, (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨(fQ p).1, k⟩))).2⟩)
          le_rfl hgv) hcase
      exact ⟨g, u8 (sdiff_subset_sdiff Subset.rfl s1) le_rfl h1,
        fun σ h => h2 σ (sdiff_subset_sdiff Subset.rfl s1 h)⟩
  by_cases hca : ({c, a} : Finset V) ∈ K ∧ ({c, a} : Finset V) ∈ S
  · have ac : ({a, c} : Finset V) = {c, a} := pair_comm a c
    exact go {{b}, {c}, {a}, {a, c}} (mem_insert_self _ _)
      (insert_subset_iff.mpr ⟨hb, insert_subset_iff.mpr ⟨hc, insert_subset_iff.mpr
        ⟨ha, singleton_subset_iff.mpr (by rw [ac]; exact hca.1)⟩⟩⟩)
      (insert_subset_insert _ (insert_subset_insert _
        (singleton_subset_iff.mpr (mem_insert_self _ _))))
      (fun _ _ => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_singleton.mpr ac.symm)))) (Or.inr ⟨rfl, by rw [ac]; exact hca.2⟩)
  · refine go K₀ (mem_insert_self _ _)
      (insert_subset_iff.mpr ⟨hb, insert_subset_iff.mpr ⟨hc, singleton_subset_iff.mpr ha⟩⟩)
      Subset.rfl (fun x y => (hca ⟨x, y⟩).elim) (Or.inl ⟨Subset.rfl, fun haS => ?_⟩)
    have no : ∀ e ∈ q0 B 2, a ∈ e → e ∉ K := fun e he ae eK => by
      rcases by simpa using f4 (hK eK) (fQ he).2 with
        rfl | rfl | rfl
      exacts [hab_n eK (fQ he).1, by simp [hab, hac] at ae, hca_n (z9.mpr
        ⟨(fQ he).1, card_pair hac.symm, eK, fun h => hca ⟨eK, h⟩⟩)]
    obtain ⟨ga, hga⟩ := s5 hB (fQ haS).1 no (fun _ => oz hK) hωB
    exact ⟨ga, u8 (fun s hs => let ⟨sS, as, s2⟩ := fQ hs
      let sB := (fQ sS).1; mem_sdiff.mpr ⟨c6 sB as s2, fun m => no s
        (gQ ⟨sB, (oz hK m).antisymm s2⟩) as m⟩) le_rfl hga⟩
private lemma iz {C K : Finset (Finset V)} (hC : IsHochsterConstructibleFaces 3 C)
    (hamb : y7 C) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hK : K = j4 u v w) {gBd : Finset V → G}
    (hω : IsFlatConnection (C \ K) ω) (hgBd : InGauge (q4 3 C \ K) ω H gBd) :
    o6 C K ω H gBd := by
  obtain ⟨hKc, _, hKe⟩ := vk huv hvw huw hK.subset
  have hK3 : ∀ {E}, ∀ t ∈ q0 E 3, t ∉ K := fun _ h => o9 hKc (fQ h).2
  have kflip : K = j4 w v u := hK.trans <| ext fun s => by
    simp only [j4, mem_insert, mem_singleton, pair_comm w v, pair_comm v u]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
  refine gy (P := fun C => ∀ {gBd}, IsFlatConnection (C \ K) ω →
    InGauge (q4 3 C \ K) ω H gBd → o6 C K ω H gBd) (fun s hs ha _ hω =>
      d8 (.simplex s hs) ha huv hvw huw hK.subset (jw hs hKc hω))
    ?_ hC hamb hω hgBd
  intro C₁ C₂ h₁ h₂ h₁₂ hamb ha₁ _ ih₁ ih₂ gBd hω hgBd
  rcases eq_empty_or_nonempty (z7 (C₁ ∪ C₂) K) with hm0 | ⟨e₀, he₀⟩
  · exact d8 (.union_succ h₁ h₂ h₁₂) hamb huv hvw huw hK.subset
      (n9 (.union_succ h₁ h₂ h₁₂) hamb hKc hm0 hω) hgBd
  obtain ⟨_, e02, e0K, e0n⟩ := z9.mp he₀
  obtain ⟨a₀, b₀, c₀, ab₀, bc₀, ac₀, hK0, nbd0⟩ : ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      K ⊆ j4 a b c ∧ ({a, b} : Finset V) ∉ q4 3 (C₁ ∪ C₂) :=
    (hKe e₀ e0K e02).elim (⟨u, v, w, huv, hvw, huw, hK.subset, · ▸ e0n⟩)
      fun h => ⟨w, v, u, hvw.symm, huv.symm, huw.symm, kflip.subset, pair_comm v w ▸ h ▸ e0n⟩
  rcases eq_empty_or_nonempty (z7 C₂ K) with m20 | ⟨e₂, he₂⟩
  · exact d9 h₁ h₂ h₁₂ hamb ab₀ bc₀ ac₀ hK0 nbd0 m20 hω hgBd ih₁
  rcases eq_empty_or_nonempty (z7 C₁ K) with m10 | ⟨e₁, he₁⟩
  · rw [union_comm] at hamb nbd0 hω hgBd ⊢
    exact d9 h₂ h₁ (inter_comm C₁ C₂ ▸ h₁₂) hamb ab₀ bc₀ ac₀ hK0 nbd0 m10 hω hgBd ih₂
  have sp := qz h₁ h₂ h₁₂ hamb
  have h101 : ∀ {a c} (av : a ≠ v) (vc : v ≠ c) (ac : a ≠ c), K = j4 a v c →
      ({a, v} : Finset V) ∈ z7 C₁ K → ({v, c} : Finset V) ∈ z7 C₂ K → o6 (C₁ ∪ C₂) K ω H gBd := by
    intro a c av vc ac hKeq h1av h2vc; have fa := vk av vc ac hKeq.subset
    have aS₁ := (c5 h₁ ha₁).2 a (zx (y4 h₁).1 (z9.mp h1av).1 (by simp))
    have gBd₁ := hgBd.sub (sp.bdU ▸ subset_union_left)
    obtain ⟨ga, hga, ha1, hga1⟩ : ∃ ga, InGauge (y8 (q4 3 C₁) a \ K) ω H ga ∧
        ({a} : Finset V) ∈ z8 C₁ C₂ ∧ ∀ σ ∈ y8 (z8 C₁ C₂) a \ K, ga σ = gBd σ := by
      by_cases aD : ({a} : Finset V) ∈ C₁ ∩ C₂
      · have no2 : ∀ e ∈ q0 C₂ 2, a ∈ e → e ∉ K := fun e he ae eK =>
          (fa.2.2 e eK (fQ he).2).elim
            (fun h => sp.notMem₂ h1av (h ▸ (fQ he).1))
            fun h => by simp [h, av, ac] at ae
        obtain ⟨g0, hg0⟩ := s5 h₂ (mem_inter.mp aD).2 no2
          (fun _ => oz hKc) (hω.sub subset_union_right)
        have abd := sp.vert_bd (.union_succ h₁ h₂ h₁₂) hamb aD
        obtain ⟨b₁, b₂, _, hb₁, hb₂, a1, a2, hbp⟩ := ux sp.diskD abd
        have gDa := k1 hg0 ((g0 b₁)⁻¹ * gBd b₁)
        have ob₂ := fj sp.disk₂ (fun e h => no2 e (mem_filter.mpr
            ⟨sp.sub₂ (fQ h).1, (fQ h).2⟩)) hK3 (sp.bd₂.symm ▸ hb₁)
          (sp.bd₂.symm ▸ hb₂) a1 a2 (hgBd.sub ((filter_subset _ _).trans
            (sp.bdU ▸ subset_union_right))) (gDa.subBot (n3 sp.sub₂ a))
          (by simp [H.one_mem])
        refine ⟨_, sp.bdC₁ ▸ d7 sp.diskD sp.disk₁.1.1 sp.inter₁
          (fun b hb => no2 b (gQ ⟨(mem_inter.mp (fQ hb).1).2,
            (fQ hb).2.1⟩)) (gBd₁.sub (filter_subset _ _))
          (gDa.subBot (n3 inter_subset_right a)) fun b hb ab => by
            rcases mem_insert.mp (hbp ▸ gQ ⟨hb, ab⟩) with rfl | e
            · simp [H.one_mem]
            · exact mem_singleton.mp e ▸ ob₂,
          (mem_inter.mp (sp.inter₁.symm ▸ abd)).2, fun _ h => if_pos (mem_sdiff.mp h).1⟩
      · refine ⟨gBd, u8 (fun s hs => ?_) le_rfl hgBd,
          (mem_union.mp (sp.bdC₁ ▸ aS₁)).resolve_left aD, fun _ _ => rfl⟩
        obtain ⟨hp, sK⟩ := mem_sdiff.mp hs; obtain ⟨s1, _, si⟩ := fQ hp
        exact mem_sdiff.mpr ⟨sp.bdU ▸ mem_union_left _ (sp.disk₁.1.1.2 _ ((mem_union.mp
          (sp.bdC₁ ▸ si)).resolve_left fun d => aD (zx sp.diskD.1.1 d (by simp))) s
          (subset_insert a s) ((y4 h₁).1.1 s (fQ s1).1)), sK⟩
    have s1 : z8 C₁ C₂ ⊆ q4 3 C₁ := sp.bdC₁ ▸ subset_union_right
    obtain ⟨g₁Bd, hg₁Bd, hveq⟩ := bu h₁ ha₁ ac.symm av vc.symm
      (hKeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
      (hKeq ▸ mem_insert_self _ _) (hKeq ▸ mem_insert_of_mem (mem_insert_self _ _))
      ((f9 a v c).trans (f9 v c a) ▸ fa.1) aS₁ (fun h => (fa.2.1 h).elim)
      (z9.mp h1av).2.2.2 (fun h => sp.notMem₁ h2vc (z9.mp h).1)
      (hω.sub subset_union_left) hga
    obtain ⟨g₁, hg₁, hbd₁⟩ := ih₁ (hω.sub subset_union_left) hg₁Bd
    have hi10 := eq_empty_iff_forall_notMem.mpr fun e he =>
      let eU : e ∈ q4 3 (C₁ ∪ C₂) := sp.bdU ▸ mem_union_left _ (w2.mp he).1
      (fa.2.2 e (w2.mp he).2.2.1 (w2.mp he).2.1).elim
        (fun h => (z9.mp (sp.int₁ h1av)).2.2.2 (h ▸ eU))
        fun h => (z9.mp (sp.int₂ h2vc)).2.2.2 (h ▸ eU)
    obtain ⟨tr, htr, r3, atr⟩ := sp.disk₁.1.2.2.2 {a} ha1
    have trm : tr ∈ q0 (z8 C₁ C₂) 3 := gQ ⟨htr, r3⟩
    have trp := c6 htr (singleton_subset_iff.mp atr) (by omega)
    have hm₁ := (yq sp.disk₁ hi10 hK3 gBd₁ (hg₁Bd.sub s1) trm (by
      rw [hveq tr (mem_sdiff.mpr ⟨n3 s1 a trp, hK3 _ trm⟩),
        hga1 tr (mem_sdiff.mpr ⟨trp, hK3 _ trm⟩)]; simp [H.one_mem])).trans (hbd₁.mono s1)
    rw [union_comm] at hamb hgBd ⊢
    exact jx h₂ h₁ (inter_comm C₁ C₂ ▸ h₁₂) hamb hgBd hg₁ hm₁ (ih₂ (hω.sub subset_union_right))
  rcases hKe e₁ (z9.mp he₁).2.2.1 (z9.mp he₁).2.1 with rfl | rfl <;>
    rcases hKe e₂ (z9.mp he₂).2.2.1 (z9.mp he₂).2.1 with rfl | rfl
  · exact (sp.notMem₂ he₁ (z9.mp he₂).1).elim
  · exact h101 huv hvw huw hK he₁ he₂
  · exact h101 hvw.symm huv.symm huw.symm kflip (pair_comm v w ▸ he₁) (pair_comm u v ▸ he₂)
  · exact (sp.notMem₂ he₁ (z9.mp he₂).1).elim
private lemma cy {C K : Finset (Finset V)} (hC : IsHochsterConstructibleFaces 3 C)
    (ha : y7 C) {a b c : V} (hK : K = triangleCycleFaces a b c) (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (hn : ({c, a} : Finset V) ∉ C) {gBd : Finset V → G}
    (hω : IsFlatConnection (C \ K) ω) (hgBd : InGauge (q4 3 C \ K) ω H gBd) :
    o6 C K ω H gBd := by
  have hd : ∀ {X}, X ⊆ C → X \ K = X \ j4 a b c := fun hX =>
    sQ (sdiff_subset_sdiff Subset.rfl (hK ▸ (vk hab hbc hac Subset.rfl).1))
      fun s hs => mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1, fun m => by
        have ns := (mem_sdiff.mp hs).2
        rcases by simpa only [hK, triangleCycleFaces, mem_insert, mem_singleton] using m with
          rfl | rfl | rfl | rfl | rfl | rfl <;> simp [j4] at ns
        exact hn (hX (mem_sdiff.mp hs).1)⟩
  have dC := hd Subset.rfl; have dS := hd (show q4 3 C ⊆ C from filter_subset _ C)
  obtain ⟨g, hg, hbd⟩ := iz hC ha hab hbc hac rfl (by rwa [← dC]) (by rwa [← dS])
  exact ⟨g, by rwa [dC], fun σ h => hbd σ (by rwa [← dS])⟩
private lemma bx {A B : Finset (Finset V)} (hA : IsHochsterConstructibleFaces 3 A)
    (hB : IsHochsterConstructibleFaces 3 B) (hAB : IsHochsterConstructibleFaces 2 (A ∩ B))
    (haAB : y7 (A ∪ B))
    (ihA : ∀ {a b c}, a ≠ b → b ≠ c → a ≠ c → IsFlatConnection (A \ triangleCycleFaces a b c) ω →
      IsGaugeTrivial (q4 3 A \ triangleCycleFaces a b c) ω →
      IsGaugeCyclic (A \ triangleCycleFaces a b c) ω)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {gBd : Finset V → G}
    (hω : IsFlatConnection ((A ∪ B) \ triangleCycleFaces a b c) ω)
    (hgBd : InGauge (q4 3 (A ∪ B) \ triangleCycleFaces a b c) ω ⊥ gBd)
    (hab_i : ({a, b} : Finset V) ∈ z7 (A ∪ B) (triangleCycleFaces a b c))
    (hbc_i : ({b, c} : Finset V) ∈ z7 (A ∪ B) (triangleCycleFaces a b c))
    (hmode : let K := triangleCycleFaces a b c; z7 B K = ∅ ∨ (({a, b} : Finset V) ∈ z7 A K ∧
        ({b, c} : Finset V) ∈ z7 B K ∧ ({c, a} : Finset V) ∉ z7 B K ∧
        ({c, a} : Finset V) ∉ x8 (z8 B A) K)) :
    IsGaugeCyclic ((A ∪ B) \ triangleCycleFaces a b c) ω := by
  set Ka := triangleCycleFaces a b c; set D := A ∩ B
  have fsA := (y4 hA).1; have fsB := (y4 hB).1
  have haA := p5 haAB fsA subset_union_left
  have haB := p5 haAB fsB subset_union_right
  have sp := qz hA hB hAB haAB; have hD := sp.diskD
  have hωA := hω.sub subset_union_left; have hωB := hω.sub subset_union_right
  have hK3 : ∀ {E}, ∀ t ∈ q0 E 3, t ∉ Ka := fun _ h => o9 Subset.rfl (fQ h).2
  have nbd_ab := (z9.mp hab_i).2.2.2; have nbd_bc := (z9.mp hbc_i).2.2.2
  have hhi : ∀ {E}, E ⊆ q4 3 (A ∪ B) → x8 E Ka = ∅ ∨ x8 E Ka = {{c, a}} :=
    fun hE => (eq_empty_or_nonempty _).imp_right (rz fun e he => by
      obtain ⟨eM, e2, eK, _⟩ := w2.mp he
      rcases by simpa using f4 eK e2 with rfl | rfl | rfl
      exacts [(nbd_ab (hE eM)).elim, (nbd_bc (hE eM)).elim, mem_singleton_self _])
  have dAgr : ∀ {H' : Subgroup G} {g₁ g₂} {e}, e ∈ ({{a, b}, {b, c}, {c, a}} : Finset _) →
      e ∉ D → InGauge (D \ Ka) ω H' g₁ → InGauge (D \ Ka) ω H' g₂ →
      w7 (q3 2 D \ Ka) H' g₁ g₂ → w7 (D \ Ka) H' g₁ g₂ := fun em en =>
    iu hD hab hbc hac Subset.rfl fun h =>
      en (fQ (mem_inter.mp (h em)).1).1
  have u1 : z8 A B ⊆ q4 3 (A ∪ B) := sp.bdU ▸ subset_union_left
  have u2 : z8 B A ⊆ q4 3 (A ∪ B) := sp.bdU ▸ subset_union_right
  have sDA : D ⊆ q4 3 A := sp.bdC₁ ▸ subset_union_left
  have s1A : z8 A B ⊆ q4 3 A := sp.bdC₁ ▸ subset_union_right
  rcases hmode with hmB0 | ⟨habA, hbcB, hca_nB, hca_nDB⟩
  · obtain ⟨gB0, hgB0⟩ := n9 hB haB Subset.rfl hmB0 hωB
    rcases hhi u2 with hiDB0 | hiDBca
    · obtain ⟨gB, hgB, mDB⟩ := xk sp.disk₂ sp.sub₂ hiDB0 hK3 (hgBd.sub u2) hgB0
      have eqB : ∀ {x}, x ∈ q3 2 D → x ∉ Ka → gBd x = gB x := fun xb k =>
        eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (mDB _ (mem_sdiff.mpr ⟨(sp.bd₁₂ xb).2, k⟩)))
      have hABd : IsGaugeTrivial (q4 3 A \ Ka) ω := ⟨_, sp.bdC₁ ▸ union_comm (z8 A B) _
        ▸ k3 sp.disk₁.1.1 hD.1.1 (hgBd.sub u1) (hgB.sub inter_subset_right) fun σ h =>
          let ⟨i, k⟩ := mem_sdiff.mp h; mDB σ (mem_sdiff.mpr ⟨(mem_inter.mp (sp.inter₁₂.symm ▸
            sp.inter₁ ▸ inter_comm (z8 A B) D ▸ i)).2, k⟩)⟩
      rcases eq_empty_or_nonempty (x8 D Ka) with hmD0 | ⟨eD, heD⟩
      · obtain ⟨γ, gA, hgA⟩ := ihA hab hbc hac hωA hABd
        obtain ⟨gB', hgB', ha⟩ := xk hD inter_subset_right hmD0 hK3 (hgA.sub inter_subset_left) hgB
        exact ⟨γ, _, k3 fsA fsB hgA (hgB'.subBot Subset.rfl) ha⟩
      rcases eq_empty_or_nonempty (z7 A Ka) with hmA0 | ⟨ea, hea⟩
      · obtain ⟨gA0, hgA0⟩ := n9 hA haA Subset.rfl hmA0 hωA
        rcases hhi u1 with hiDA0 | hiDAca
        · obtain ⟨gA, hgA, mDA⟩ := xk sp.disk₁ sp.sub₁ hiDA0 hK3 (hgBd.sub u1) hgA0
          exact iw fsA fsB hD hab hbc hac Subset.rfl hgA hgB
            fun x hx => let ⟨xb, k⟩ := mem_sdiff.mp hx; (eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp
              (mDA x (mem_sdiff.mpr ⟨(sp.bd₁₂ xb).1, k⟩)))).symm.trans (eqB xb k)
        · obtain ⟨γ, gA', hgA', mDA⟩ := s6 sp.disk₁ sp.sub₁ hiDAca hK3 (hgBd.sub u1) hgA0
          exact ⟨γ, _, k3 fsA fsB (hgA'.subBot Subset.rfl) (hgB.subBot Subset.rfl)
            (dAgr (by simp) (sp.notMemD₁ (hiDAca.symm ▸ mem_singleton_self _))
              (hgA'.subBot inter_subset_left) (hgB.subBot inter_subset_right) fun x hx =>
                let ⟨xb, k⟩ := mem_sdiff.mp hx
                eqB xb k ▸ mDA.symm x (mem_sdiff.mpr ⟨(sp.bd₁₂ xb).1, k⟩))⟩
      obtain ⟨γ, gA, hgA⟩ := ihA hab hbc hac hωA hABd; set H' := Subgroup.zpowers γ
      have hgAD := hgA.sub (inter_subset_left (s₂ := B))
      have ea_nD : ea ∉ D := fun d => (z9.mp hea).2.2.2 (sDA d)
      rcases hhi u1 with hiDA0 | hiDAca
      · obtain ⟨t0, ht0⟩ := wq sp.disk₁.1; set c₀ := (gBd t0)⁻¹ * gA t0
        have hgB' : InGauge (B \ Ka) ω H' _ := (k1 hgB c₀).subBot Subset.rfl
        exact ⟨γ, _, k3 fsA fsB hgA hgB' (dAgr (f4 (z9.mp hea).2.2.1 (z9.mp hea).2.1) ea_nD
          hgAD (hgB'.sub inter_subset_right) fun x hx => by
            obtain ⟨xb, k⟩ := mem_sdiff.mp hx; change (gA x)⁻¹ * (gB x * c₀) ∈ H'; rw [← eqB xb k]
            exact yq sp.disk₁ hiDA0 hK3 (hgA.sub sp.sub₁)
              ((k1 (hgBd.sub u1) c₀).subBot Subset.rfl) ht0 (by simp [c₀]) x
              (mem_sdiff.mpr ⟨(sp.bd₁₂ xb).1, k⟩))⟩
      · set P : Finset (Finset V) := {{a, b}, {b, c}}
        have hp2 : ∀ {x}, x ∈ z7 (A ∪ B) Ka → x ∈ P := fun hx => by
          obtain ⟨_, x2, xK, xn⟩ := z9.mp hx
          rcases by simpa using f4 xK x2 with rfl | rfl | rfl
          exacts [mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _),
            (xn (u1 (w2.mp (hiDAca.symm ▸ mem_singleton_self _)).1)).elim]
        have hmD1 : x8 D Ka = {eD} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr heD)
          ((card_le_card (t := P.erase ea) fun x m => mem_erase.mpr
            ⟨fun h => ea_nD (h ▸ (w2.mp m).1), hp2 (sp.intD m)⟩).trans
            (by rw [card_singleton, card_erase_of_mem (hp2 (sp.int₁ hea))]
                have : P.card ≤ 2 := card_le_two; omega))).symm
        obtain ⟨yD, eqD⟩ : ∃ yD, eD = {yD, b} := (mem_insert.mp (hp2 (sp.intD heD))).elim
          (⟨a, ·⟩) fun h => ⟨c, (mem_singleton.mp h).trans (pair_comm b c)⟩
        by_cases hbbd : ({b} : Finset V) ∈ q4 2 D
        · have noDA : ∀ e ∈ q0 (z8 A B) 2, b ∈ e → e ∉ Ka := fun e he be eK => by
            rcases by simpa using f4 eK (fQ he).2 with
              rfl | rfl | rfl
            exacts [nbd_ab (u1 (fQ he).1), nbd_bc (u1 (fQ he).1),
              by simp [hbc, hab.symm] at be]
          have hno : ∀ d ∈ q3 2 D, b ∈ d → d ∉ Ka := fun d hd =>
            noDA d (gQ ⟨(sp.bd₁₂ hd).1, (fQ hd).2.1⟩)
          obtain ⟨b₀, _, _, hb₀, _, bb₀, _, _⟩ := ux hD hbbd
          set c₀ := (gBd b₀)⁻¹ * gA b₀
          have hgB' : InGauge (B \ Ka) ω H' _ := (k1 hgB c₀).subBot Subset.rfl
          have hgBD := hgB'.sub (inter_subset_right (s₁ := A))
          have hall : ∀ d ∈ q3 2 D, b ∈ d → (gA d)⁻¹ * (gB d * c₀) ∈ H' := fun d hd bd =>
            eqB hd (hno d hd bd) ▸ fj sp.disk₁ noDA hK3 (sp.bd₁.symm ▸ hb₀)
              (sp.bd₁.symm ▸ hd) bb₀ bd (hgA.sub ((filter_subset _ _).trans sp.sub₁))
              ((k1 (hgBd.sub u1) c₀).subBot (filter_subset _ _)) (by simp [c₀])
          obtain ⟨t₁, ht₁, h3, s₁⟩ := hD.1.2.2.2 b₀ (fQ hb₀).1
          exact ⟨γ, _, k3 fsA fsB hgA hgB' (br hD hK3 (eqD ▸ hmD1) hgAD hgBD
            (gQ ⟨ht₁, h3⟩) ((u6 hgAD hgBD
              (mem_sdiff.mpr ⟨(fQ hb₀).1, hno _ hb₀ bb₀⟩)
              (mem_sdiff.mpr ⟨ht₁, hK3 _ (gQ ⟨ht₁, h3⟩)⟩) s₁).mp (hall b₀ hb₀ bb₀))
            fun _ => ⟨hno, fun _ _ d hd _ bd _ => hall d hd bd⟩)⟩
        · obtain ⟨td, htd⟩ := wq hD.1
          have hgB' : InGauge (B \ Ka) ω H' _ := (k1 hgB ((gB td)⁻¹ * gA td)).subBot Subset.rfl
          exact ⟨γ, _, k3 fsA fsB hgA hgB' (br hD hK3 (eqD ▸ hmD1) hgAD
            (hgB'.sub inter_subset_right) htd (by simp) fun h => (hbbd h).elim)⟩
    · obtain ⟨γ, gB', hgB', mDB⟩ := s6 sp.disk₂ sp.sub₂ hiDBca hK3 (hgBd.sub u2) hgB0
      obtain ⟨g, hg, _⟩ := jx hA hB hAB haAB (hgBd.subBot Subset.rfl)
        (hgB'.subBot Subset.rfl) mDB (cy hA haA rfl hab hbc hac
          (sp.notMem₁_of_D₂ (hiDBca.symm ▸ mem_singleton_self _)) hωA)
      exact ⟨γ, g, hg⟩
  · have ab_nB := sp.notMem₂ habA; have bc_nA := sp.notMem₁ hbcB
    have hbD : ({b} : Finset V) ∈ D := mem_inter.mpr
      ⟨zx fsA (z9.mp habA).1 (mem_insert_of_mem (mem_singleton_self b)),
        zx fsB (z9.mp hbcB).1 (mem_insert_self b _)⟩
    have hbbd := sp.vert_bd (.union_succ hA hB hAB) haAB hbD
    have sDB : D ⊆ q4 3 B := sp.bdC₂ ▸ subset_union_left
    have s2B : z8 B A ⊆ q4 3 B := sp.bdC₂ ▸ subset_union_right
    have noK : ∀ e : Finset V, e.card = 2 → b ∈ e → e ∈ q4 3 A ∪ z8 B A → e ∉ Ka :=
      fun e e2 be eU eK => by
        rcases by simpa using f4 eK e2 with rfl | rfl | rfl
        exacts [(mem_union.mp eU).elim (z9.mp habA).2.2.2 (ab_nB <| sp.sub₂ ·),
          (mem_union.mp eU).elim (fun h => bc_nA (fQ h).1)
            ((z9.mp hbcB).2.2.2 <| s2B ·), by simp [hbc, hab.symm] at be]
    have lkS := (c5 hA haA).1.2.2.2.1 b (sDA hbD)
    have lk : ∀ {τ}, τ ∈ y0 D b ↔ b ∉ τ ∧ τ.Nonempty ∧ insert b τ ∈ D := y3 hD.1.1
    obtain ⟨g0, hg0⟩ := d6 hD.1.1 (fun τ hτ => let ⟨h1, h2, h3⟩ := lk.mp hτ
      mem_sdiff.mpr ⟨h3, if c2 : (insert b τ).card = 2 then
        noK _ c2 (mem_insert_self b τ) (mem_union_left _ (sDA h3))
      else o9 Subset.rfl (by
        have := h2.card_pos; have := hD.1.2.2.1 _ h3; rw [card_insert_of_notMem h1] at *; omega)⟩)
      (hωA.sub inter_subset_left) <| ip
      ⟨fun _ h => (lk.mp h).2.1, fun _ h _ s ne => let ⟨x, _, z⟩ := lk.mp h
        lk.mpr ⟨(x <| s ·), ne, hD.1.1.2 _ z _ (insert_subset_insert b s) (insert_nonempty b _)⟩⟩
      (fun _ h => by have := hD.1.2.2.1 _ (lk.mp h).2.2
                     rw [card_insert_of_notMem (lk.mp h).1] at this; omega)
      fun Z hZ hne h0 => (o0 lkS.1.1 (by omega)
        (fun s hs => by obtain ⟨y, rfl⟩ := card_eq_one.mp (fQ hs).2
                        simpa only [singleton_subset_iff] using (lkS.2.2 y (fQ hs).1).le)
        lkS.2.1 (hZ.trans (filter_subset_filter _
          (image_subset_image (filter_subset_filter _ sDA)))) (h0.symm ▸ empty_subset _)).elim
        hne.ne_empty fun ha => by
          obtain ⟨t, ht, h3, xt⟩ := sp.disk₁.1.2.2.2 {b} (mem_inter.mp (sp.inter₁.symm ▸ hbbd)).2
          have xi := singleton_subset_iff.mp xt
          have hr : t.erase b ∈ q0 (y0 (q4 3 A) b) 2 := mem_filter.mpr
            ⟨mem_image_of_mem _ (gQ ⟨s1A ht, xi, by omega⟩),
              by rw [card_erase_of_mem xi, h3]⟩
          have : t.card ≤ 2 := hD.2.2.2.2.2.1.2.2.1 t (sp.inter₁ ▸ mem_inter.mpr
            ⟨insert_erase xi ▸ (lk.mp (fQ (hZ (ha ▸ hr))).1).2.2, ht⟩); omega
    obtain ⟨b₁, b₂, _, _, _, _, _, hbp⟩ := ux hD hbbd
    set μ := (gBd b₂)⁻¹ * (g0 b₂ * ((g0 b₁)⁻¹ * gBd b₁)); set H' := Subgroup.zpowers μ
    let gv (E : Finset (Finset V)) (σ : Finset V) :=
      if σ ∈ y8 E b then gBd σ else g0 σ * ((g0 b₁)⁻¹ * gBd b₁)
    have hgl : ∀ {E}, y2 E → D ∩ E = q4 2 D → E ⊆ q4 3 (A ∪ B) →
        InGauge (y8 (D ∪ E) b \ Ka) ω H' (gv E) := fun hE hi hs =>
      d7 hD hE hi (fun d hd bd => noK d (fQ hd).2.1 bd
        (mem_union_left _ (sDA (fQ hd).1))) (hgBd.subBot ((filter_subset _ _).trans hs))
        ((k1 hg0 ((g0 b₁)⁻¹ * gBd b₁)).subBot Subset.rfl) fun d hd bd =>
          (mem_insert.mp (hbp ▸ gQ ⟨hd, bd⟩)).elim (fun e => by simp [e])
            fun e => by rw [mem_singleton.mp e]; exact Subgroup.mem_zpowers μ
    have dm : ∀ {X E} {gX : Finset V → G}, w8 E → x8 E Ka = ∅ →
        D ∩ E = q4 2 D → E ⊆ q4 3 (A ∪ B) → E ⊆ q4 3 X → InGauge (q4 3 X \ Ka) ω H' gX →
        (∀ σ ∈ y8 (q4 3 X) b \ Ka, gX σ = gv E σ) → w7 (E \ Ka) H' gBd gX :=
      fun {X E gX} hE hi0 hi sU sX hgX eX => by
        obtain ⟨t, ht, h3, s⟩ := hE.1.2.2.2 {b} (mem_inter.mp (hi.symm ▸ hbbd)).2
        have tm : t ∈ q0 E 3 := gQ ⟨ht, h3⟩
        have tp := c6 ht (singleton_subset_iff.mp s) (by omega)
        exact yq hE hi0 hK3 (hgBd.subBot sU) (hgX.sub sX) tm (by
          rw [eX t (mem_sdiff.mpr ⟨n3 sX b tp, hK3 t tm⟩)]; simp [gv, tp, H'.one_mem])
    have aK : ({a} : Finset V) ∈ Ka := mem_insert_self _ _
    have bK : ({b} : Finset V) ∈ Ka := mem_insert_of_mem (mem_insert_self _ _)
    have cK : ({c} : Finset V) ∈ Ka := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    obtain ⟨gBBd, hgBBd, hBBeq⟩ := bu hB haB hab hbc hac aK bK cK Subset.rfl (sDB hbD)
      (fun _ => ab_nB) (z9.mp hbcB).2.2.2 hca_nB hωB
      (sp.bdC₂.symm ▸ hgl sp.disk₂.1.1 sp.inter₂ u2)
    obtain ⟨gB, hgB, hbdB⟩ := cy hB haB (f9 a b c) hbc hac.symm hab.symm ab_nB hωB hgBBd
    have hmBB := dm sp.disk₂ ((hhi u2).resolve_right fun h =>
      hca_nDB (h.symm ▸ mem_singleton_self _)) sp.inter₂ u2 s2B hgBBd hBBeq
    by_cases hcaA : ({c, a} : Finset V) ∈ z7 A Ka
    · obtain ⟨g, hg, _⟩ := jx hA hB hAB haAB (hgBd.subBot Subset.rfl) hgB
        (hmBB.trans (hbdB.mono s2B))
        (cy hA haA (f9 c a b).symm hac.symm hab hbc.symm bc_nA hωA)
      exact ⟨μ, g, hg⟩
    · obtain ⟨gABd, hgABd, hABeq⟩ := bu hA haA hbc.symm hab.symm hac.symm cK bK aK
        (sx a b c).subset (sDA hbD) (fun _ => pair_comm b c ▸ bc_nA)
        (pair_comm a b ▸ (z9.mp habA).2.2.2) (pair_comm c a ▸ hcaA) hωA
        (sp.bdC₁.symm ▸ hgl sp.disk₁.1.1 sp.inter₁ u1)
      obtain ⟨gA, hgA, hbdA⟩ := cy hA haA (f9 c a b).symm hac.symm hab hbc.symm bc_nA hωA hgABd
      have hmD : w7 (D \ Ka) H' gABd gBBd := by
        rcases eq_empty_or_nonempty (x8 D Ka) with hmD0 | ⟨eD, heD⟩
        · obtain ⟨td, htd, h3, xt⟩ := hD.1.2.2.2 {b} hbD
          have tm : td ∈ q0 D 3 := gQ ⟨htd, h3⟩
          have pD := c6 htd (singleton_subset_iff.mp xt) (by omega)
          have hnot : ∀ {E}, D ∩ E = q4 2 D → td ∉ y8 E b := fun hi m => by
            have : td.card ≤ 2 := hD.2.2.2.2.2.1.2.2.1 td
              (hi ▸ mem_inter.mpr ⟨htd, (fQ m).1⟩); omega
          exact yq hD hmD0 hK3 (hgABd.sub sDA) (hgBBd.sub sDB) tm (by
            rw [hABeq td (mem_sdiff.mpr ⟨n3 sDA b pD, hK3 _ tm⟩),
              hBBeq td (mem_sdiff.mpr ⟨n3 sDB b pD, hK3 _ tm⟩)]
            simp [gv, hnot sp.inter₁, hnot sp.inter₂])
        have hiDA0 := (hhi u1).resolve_right fun h1 => by
          obtain ⟨dD, d2, dK, _⟩ := w2.mp heD
          rcases by simpa using f4 dK d2 with rfl | rfl | rfl
          exacts [(z9.mp habA).2.2.2 (sDA dD), bc_nA (mem_inter.mp dD).1,
            sp.notMemD₁ (h1.symm ▸ mem_singleton_self _) dD]
        have hmAB := dm sp.disk₁ hiDA0 sp.inter₁ u1 s1A hgABd hABeq
        exact dAgr (by simp) (fun d => bc_nA (mem_inter.mp d).1) (hgABd.sub sDA) (hgBBd.sub sDB)
          fun x hx => let ⟨xb, k⟩ := mem_sdiff.mp hx
            uj (hmAB.symm x (mem_sdiff.mpr ⟨(sp.bd₁₂ xb).1, k⟩))
              (hmBB x (mem_sdiff.mpr ⟨(sp.bd₁₂ xb).2, k⟩))
      exact ⟨μ, _, k3 fsA fsB hgA hgB ((hbdA.mono sDA).symm.trans (hmD.trans (hbdB.mono sDB)))⟩

end Gauge
private lemma ed {G : Type*} [Group G] {C : Finset (Finset V)}
    (hC : IsHochsterConstructibleFaces 3 C) (hamb : y7 C)
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    {ω : Finset V → Finset V → G}
    (hω : IsFlatConnection (C \ triangleCycleFaces u v w) ω)
    (hbd : IsGaugeTrivial (q4 3 C \ triangleCycleFaces u v w) ω) :
    IsGaugeCyclic (C \ triangleCycleFaces u v w) ω := by
  refine gy (P := fun C => ∀ {u v w}, u ≠ v → v ≠ w → u ≠ w →
    IsFlatConnection (C \ triangleCycleFaces u v w) ω →
    IsGaugeTrivial (q4 3 C \ triangleCycleFaces u v w) ω →
    IsGaugeCyclic (C \ triangleCycleFaces u v w) ω) (fun s hs _ _ _ _ _ _ _ hω _ =>
      let ⟨g, hg⟩ := jw hs Subset.rfl hω; ⟨1, g, hg.subBot Subset.rfl⟩)
    ?_ hC hamb huv hvw huw hω hbd
  rintro C₁ C₂ h₁ h₂ h₁₂ hamb _ _ ih₁ ih₂ u₀ v₀ w₀ uv₀ vw₀ uw₀ hω ⟨gBd, hgBd⟩
  by_cases hle1 : (z7 (C₁ ∪ C₂) (triangleCycleFaces u₀ v₀ w₀)).card ≤ 1
  · exact rq (.union_succ h₁ h₂ h₁₂) hamb Subset.rfl hle1 hω
  have m3 : ∀ {a b c e}, e ∈ z7 (C₁ ∪ C₂) (triangleCycleFaces a b c) →
      e ∈ ({{a, b}, {b, c}, {c, a}} : Finset _) :=
    fun h => f4 (z9.mp h).2.2.1 (z9.mp h).2.1
  obtain ⟨e₁', h1', e₂', h2', ne'⟩ := one_lt_card.mp (Nat.lt_of_not_ge hle1)
  obtain ⟨u, v, w, huv, hvw, huw, hK0, rfl, rfl⟩ := d5 uv₀ vw₀ uw₀ (m3 h1') (m3 h2') ne'
  rw [hK0] at hω hgBd h1' h2' ⊢; set K := triangleCycleFaces u v w
  have side2 : ∀ {x y z} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z), K = triangleCycleFaces x y z →
      ({x, y} : Finset V) ∈ z7 (C₁ ∪ C₂) K → ({y, z} : Finset V) ∈ z7 (C₁ ∪ C₂) K →
      (z7 C₁ K = ∅ ∨ (({x, y} : Finset V) ∈ z7 C₂ K ∧
        ({y, z} : Finset V) ∈ z7 C₁ K ∧ ({z, x} : Finset V) ∉ z7 C₁ K ∧
        ({z, x} : Finset V) ∉ x8 (z8 C₁ C₂) K)) → IsGaugeCyclic ((C₁ ∪ C₂) \ K) ω :=
    fun xy yz xz ke j1 j2 md => by
      rw [ke] at hω hgBd j1 j2 md ⊢; rw [union_comm] at hω hgBd j1 j2 ⊢
      exact bx h₂ h₁ (inter_comm C₁ C₂ ▸ h₁₂) (union_comm C₁ C₂ ▸ hamb) ih₂
        xy yz xz hω hgBd j1 j2 md
  rcases eq_empty_or_nonempty (z7 C₂ K) with m20 | ⟨e₂, he₂⟩
  · exact bx h₁ h₂ h₁₂ hamb ih₁ huv hvw huw hω hgBd h1' h2' (Or.inl m20)
  rcases eq_empty_or_nonempty (z7 C₁ K) with m10 | ⟨e₁, he₁⟩
  · exact side2 huv hvw huw rfl h1' h2' (Or.inl m10)
  have sp := qz h₁ h₂ h₁₂ hamb
  obtain ⟨a, b, c, hab, hbc, hac, hKe, rfl, rfl⟩ := d5 huv hvw huw
    (m3 (sp.int₁ he₁)) (m3 (sp.int₂ he₂)) fun h => sp.notMem₂ he₁ (z9.mp (h ▸ he₂)).1
  have i1 := sp.int₁ he₁; have i2 := sp.int₂ he₂
  by_cases h32 : ({c, a} : Finset V) ∉ z7 C₂ K ∧ ({c, a} : Finset V) ∉ x8 (z8 C₂ C₁) K
  · rw [show K = _ from hKe] at hω hgBd he₁ he₂ i1 i2 h32 ⊢
    exact bx h₁ h₂ h₁₂ hamb ih₁ hab hbc hac hω hgBd i1 i2 (Or.inr ⟨he₁, he₂, h32.1, h32.2⟩)
  refine side2 hbc.symm hab.symm hac.symm (hKe.trans (sx a b c)) (pair_comm b c ▸ i2)
    (pair_comm a b ▸ i1) (Or.inr ⟨pair_comm b c ▸ he₂, pair_comm a b ▸ he₁, ?_⟩)
  rw [pair_comm a c]
  by_cases hm : ({c, a} : Finset V) ∈ z7 C₂ K
  · exact ⟨fun h => sp.notMem₁ hm (z9.mp h).1, fun h => (z9.mp
      (sp.int₂ hm)).2.2.2 (sp.bdU ▸ mem_union_left _ (w2.mp h).1)⟩
  · have m2 := by_contra fun h => h32 ⟨hm, h⟩
    exact ⟨fun h => (z9.mp (sp.int₁ h)).2.2.2 (sp.bdU ▸ mem_union_right _ (w2.mp m2).1),
      fun m1 => (w2.mp m1).2.2.2 (sp.bd₁.symm ▸ qk (sp.inter₁₂ ▸
        mem_inter.mpr ⟨(w2.mp m1).1, (w2.mp m2).1⟩) (card_pair hac.symm))⟩

end Holonomy

/-- Combinatorial `3`-ball (`3`-pseudomanifold with `H₃ = 0` and pseudomanifold links). -/
def IsCombinatorialThreeBall {V : Type*} [DecidableEq V] (K : FinSimplicialComplex V) : Prop :=
  IsPure 3 K ∧
  (∀ s ∈ K.faces, s.card = 3 → (K.faces.filter fun t => t.card = 4 ∧ s ⊆ t).card ≤ 2) ∧
  (∀ γ ⊆ K.faces.filter (fun t => t.card = 4), γ.Nonempty →
    ∃ s : Finset V, s.card = 3 ∧ Odd (γ.filter fun t => s ⊆ t).card) ∧
  (∀ v : V, ({v} : Finset V) ∈ K.faces →
    (∀ e ∈ K.faces, v ∉ e → e.card = 2 → insert v e ∈ K.faces →
      (K.faces.filter fun t => t.card = 4 ∧ insert v e ⊆ t).card ≤ 2) ∧
    (∀ δ ⊆ K.faces.filter (fun t => t.card = 4 ∧ v ∈ t), δ.Nonempty →
      ∃ e : Finset V, v ∉ e ∧ e.card = 2 ∧ Odd (δ.filter fun t => insert v e ⊆ t).card))
private lemma b0 {V : Type*} [DecidableEq V]
    {K : FinSimplicialComplex V} (hK : IsCombinatorialThreeBall K) :
    y7 K.faces := by
  open Finset in
  have hfs : y2 K.faces := ⟨K.nonempty_of_mem, K.down_closed⟩
  have lk : ∀ {v r}, r ∈ y0 K.faces v → v ∉ r ∧ r.Nonempty ∧ insert v r ∈ K.faces := (y3 hfs).mp
  refine ⟨hfs, fun s h => hK.2.1 s (fQ h).1 (fQ h).2,
    fun γ hγ h0 => by_contra fun ne => let ⟨s, s3, ho⟩ := hK.2.2.1 γ hγ (nonempty_of_ne_empty ne)
      notMem_empty s (h0 ▸ x6.mpr ⟨s3, ho⟩), fun v hv => ?_⟩
  have inj : ∀ {S : Finset (Finset V)}, (∀ r ∈ S, r ∈ y0 K.faces v) →
      Set.InjOn (insert v) (S : Set (Finset V)) := fun hs _ a _ b h => by
    simpa only [erase_insert (lk (hs _ (mem_coe.mp a))).1,
      erase_insert (lk (hs _ (mem_coe.mp b))).1] using congrArg (fun t : Finset V => t.erase v) h
  refine ⟨fun e he => ?_, fun γ hγ h0 => by_contra fun ne => ?_⟩
  · obtain ⟨ve, ne, hi⟩ := lk (fQ he).1
    refine (card_le_card_of_injOn (insert v) (fun r hr => by
      obtain ⟨rl, r3, er⟩ := fQ (mem_coe.mp hr)
      exact mem_coe.mpr (gQ ⟨(lk rl).2.2, by rw [card_insert_of_notMem (lk rl).1, r3],
        insert_subset_insert v er⟩)) (inj fun _ m => (fQ m).1)).trans
      ((hK.2.2.2 v hv).1 e (hfs.2 _ hi e (subset_insert v e) ne) ve (fQ he).2 hi)
  · obtain ⟨e, ve, e2, ho⟩ := (hK.2.2.2 v hv).2 (γ.image (insert v)) (fun _ ht => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp ht; obtain ⟨rl, r3⟩ := fQ (hγ hr)
      exact gQ ⟨(lk rl).2.2, by rw [card_insert_of_notMem (lk rl).1, r3],
        mem_insert_self v r⟩) ((nonempty_of_ne_empty ne).image _)
    rw [show (γ.image (insert v)).filter (insert v e ⊆ ·) = (γ.filter (e ⊆ ·)).image (insert v) by
      ext t; simp only [mem_filter, mem_image]
      exact ⟨by rintro ⟨⟨r, hr, rfl⟩, u⟩; exact ⟨r, ⟨hr, fun z m =>
        (mem_insert.mp (u (mem_insert_of_mem m))).resolve_left (ve <| · ▸ m)⟩, rfl⟩,
        by rintro ⟨r, ⟨hr, u⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, insert_subset_insert v u⟩⟩,
      card_image_of_injOn (inj fun _ m => (fQ (hγ (fQ m).1)).1)] at ho
    exact notMem_empty e (h0 ▸ x6.mpr ⟨e2, ho⟩)

/-- Every boundary-trivial flat `G`-connection outside a `3`-edge cycle of a
Hochster-constructible `3`-ball is gauge-cyclic. -/
theorem three_edge_cycle_gauge_cyclic_of_hochsterConstructible {V G : Type*} [DecidableEq V]
    [Group G] {B : FinSimplicialComplex V} (hball : IsCombinatorialThreeBall B)
    (hC : IsHochsterConstructible 3 B) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    {ω : Finset V → Finset V → G} (hω : IsFlatConnection (B.faces \ triangleCycleFaces u v w) ω)
    (hbd : IsGaugeTrivial (boundary 3 B \ triangleCycleFaces u v w) ω) :
    IsGaugeCyclic (B.faces \ triangleCycleFaces u v w) ω :=
  ed hC (b0 hball)
    huv hvw huw hω hbd

/-- A type-(ii) gluing of a Hochster-constructible `3`-ball preserves single-edge
gauge-cyclicity. -/
theorem single_edge_gauge_cyclic_of_typeIIGluing {V W G : Type*} [DecidableEq V] [DecidableEq W]
    [Group G] {K' : FinSimplicialComplex V} {K : FinSimplicialComplex W}
    {q : V → W} {a b r₁ r₂ : V} (hball : IsCombinatorialThreeBall K')
    (hC' : IsHochsterConstructible 3 K') (hglue : IsTypeIIGluing K' K q a b r₁ r₂)
    (x y : W) (hxy : x ≠ y) {ω : Finset W → Finset W → G}
    (hω : IsFlatConnection (K.faces \ {{x}, {y}, {x, y}}) ω) :
    IsGaugeCyclic (K.faces \ {{x}, {y}, {x, y}}) ω := by
  open Finset in
  have hamb := b0 hball
  rcases hglue with ⟨hab, har₁, _, hbr₁, _, _, hT₁bd, hT₂bd, hnr₁₂, hcommon, hqr, hqinj, hKfaces⟩
  set Ke : Finset (Finset W) := {{x}, {y}, {x, y}}; set Ke' := K'.faces.filter (·.image q ∈ Ke)
  set ω' : Finset V → Finset V → G := fun σ τ => ω (σ.image q) (τ.image q)
  have hnob : ∀ {σ}, σ ∈ K'.faces → r₁ ∈ σ → r₂ ∉ σ := fun h m1 m2 =>
    hnr₁₂ (hamb.1.2 _ h {r₁, r₂} (by simp [insert_subset_iff, m1, m2]) (by simp))
  have hxy_of : ∀ {σ v}, σ ∈ Ke' → v ∈ σ → q v ∈ ({x, y} : Finset W) := fun hσ hv => by
    rcases by simpa only [Ke, mem_insert, mem_singleton] using (fQ hσ).2 with h | h | h
      <;> have m := h ▸ mem_image_of_mem q hv <;> simp_all
  have himg : ∀ σ ∈ K'.faces \ Ke', σ.image q ∈ K.faces \ Ke := fun σ h => by
    rw [mem_sdiff] at h ⊢
    exact ⟨hKfaces ▸ mem_image_of_mem _ h.1, fun m => h.2 (gQ ⟨h.1, m⟩)⟩
  have hω' : IsFlatConnection (K'.faces \ Ke') ω' := ⟨fun _ h => hω.1 _ (himg _ h),
    fun _ s _ t _ r p1 p2 => hω.2 _ (himg _ s) _ (himg _ t) _ (himg _ r)
      (image_subset_image p1) (image_subset_image p2)⟩
  have hqr_iff : ∀ {v}, q v = q r₁ ↔ v = r₁ ∨ v = r₂ :=
    ⟨fun h => by rcases hqinj _ r₁ h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp,
      fun h => h.elim (· ▸ rfl) (· ▸ hqr.symm)⟩
  have qab : ∀ {z c}, (c = a ∨ c = b) → q z = q c → z = c := fun hc h =>
    (hqinj _ _ h).resolve_right fun r => by
      rcases hc with rfl | rfl <;> rcases r with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> contradiction
  set T₁ : Finset V := {a, b, r₁}; set T₂ : Finset V := {a, b, r₂}
  have T₁K := (fQ hT₁bd).1; have T₂K := (fQ hT₂bd).1
  have hTi : T₁.image q = T₂.image q := by simp [T₁, T₂, image_insert, hqr]
  have hTn : T₁.image q ∉ Ke := fun h => by
    have hc : (T₁.image q).card = 3 := by
      rw [card_image_of_injOn fun u hu v hv e => (hqinj u v e).resolve_right fun r =>
          r.elim (fun e => hnob T₁K (e.1 ▸ hu) (e.2 ▸ hv)) fun e => hnob T₁K (e.2 ▸ hv) (e.1 ▸ hu),
        card_insert_of_notMem (by simp [hab, har₁]), card_pair hbr₁]
    rcases by simpa only [Ke, mem_insert, mem_singleton] using h with e | e | e <;> rw [e] at hc <;>
      [simp at hc; simp at hc; (have := card_pair hxy; omega)]
  have T₁X : T₁ ∈ K'.faces \ Ke' := mem_sdiff.mpr ⟨T₁K, fun h => hTn (fQ h).2⟩
  have T₂X : T₂ ∈ K'.faces \ Ke' := mem_sdiff.mpr ⟨T₂K, fun h => hTn (hTi ▸ (fQ h).2)⟩
  have hdesc : ∀ (γ : G) (g' : Finset V → G), InGauge (K'.faces \ Ke') ω' (Subgroup.zpowers γ) g' →
      (g' T₁)⁻¹ * g' T₂ ∈ Subgroup.zpowers γ → IsGaugeCyclic (K.faces \ Ke) ω := by
    intro γ g' hg' hT; set H := Subgroup.zpowers γ
    have hp : ∀ {σ₁ σ₂}, σ₁ ∈ K'.faces \ Ke' → σ₂ ∈ K'.faces \ Ke' → σ₁.image q = σ₂.image q →
        r₁ ∈ σ₁ → r₂ ∈ σ₂ → (g' σ₁)⁻¹ * g' σ₂ ∈ H := fun {σ₁ σ₂} x1 x2 heq m1 m2 => by
      have sub : ∀ {τ₁ τ₂ : Finset V} {r : V}, τ₁.image q = τ₂.image q →
          (∀ {z}, z ∈ τ₁ → z ∈ τ₂ → z = a ∨ z = b) → (∀ {z}, z ∈ τ₁ → z = r₁ ∨ z = r₂ → z = r) →
          τ₁ ⊆ {a, b, r} := fun he ab hr z z1 => by
        obtain ⟨z', z2, ez⟩ := mem_image.mp (he ▸ mem_image_of_mem q z1)
        rcases hqinj z z' ez.symm with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        exacts [by rcases ab z1 z2 with rfl | rfl <;> simp, by simp [hr z1 (Or.inl rfl)],
          by simp [hr z1 (Or.inr rfl)]]
      have ab : ∀ {z}, z ∈ σ₁ → z ∈ σ₂ → z = a ∨ z = b := fun {z} z1 z2 => hcommon z
        (hamb.1.2 _ (mem_sdiff.mp x1).1 {z, r₁} (by simp [insert_subset_iff, z1, m1]) (by simp))
        (hamb.1.2 _ (mem_sdiff.mp x2).1 {z, r₂} (by simp [insert_subset_iff, z2, m2]) (by simp))
      have h2 := hg' _ x2 T₂ T₂X (sub heq.symm (fun a b => ab b a) fun z2 h =>
        h.resolve_left fun e => hnob (mem_sdiff.mp x2).1 (e ▸ z2) m2)
      simp only [ω', ← heq, ← hTi] at h2
      exact d0 (hg' _ x1 T₁ T₁X (sub heq ab fun z1 h =>
        h.resolve_right fun e => hnob (mem_sdiff.mp x1).1 m1 (e ▸ z1))) hT h2
    have hdiff : ∀ {σ₁ σ₂}, σ₁ ∈ K'.faces \ Ke' → σ₂ ∈ K'.faces \ Ke' →
        σ₁.image q = σ₂.image q → ¬ σ₁ ⊆ σ₂ → (g' σ₁)⁻¹ * g' σ₂ ∈ H := fun x1 x2 heq ns => by
      obtain ⟨z, z1, z2⟩ := not_subset.mp ns
      obtain ⟨z', z2', ez⟩ := mem_image.mp (heq ▸ mem_image_of_mem q z1)
      rcases hqinj z z' ez.symm with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(z2 z2').elim, hp x1 x2 heq z1 z2', fy (hp x2 x1 heq.symm z2' z1)]
    have hpre : ∀ ρ ∈ K.faces \ Ke, ∃ σ ∈ K'.faces \ Ke', σ.image q = ρ := fun ρ hρ => by
      obtain ⟨σ, s, rfl⟩ := mem_image.mp (hKfaces ▸ (mem_sdiff.mp hρ).1)
      exact ⟨σ, mem_sdiff.mpr ⟨s, fun h => (mem_sdiff.mp hρ).2 (fQ h).2⟩, rfl⟩
    let pick (ρ : Finset W) : Finset V := if h : ρ ∈ K.faces \ Ke then (hpre ρ h).choose else ∅
    have hps : ∀ {ρ} (h : ρ ∈ K.faces \ Ke), pick ρ ∈ K'.faces \ Ke' ∧ (pick ρ).image q = ρ :=
      fun h => by simpa only [pick, dif_pos h] using (hpre _ h).choose_spec
    refine ⟨γ, fun ρ => g' (pick ρ), fun ρ₁ h1 ρ₂ h2 h12 => ?_⟩
    obtain ⟨p1, e1⟩ := hps h1; obtain ⟨p2, e2⟩ := hps h2; set p := (pick ρ₂).filter (q · ∈ ρ₁)
    have ei : p.image q = ρ₁ := ext fun z => ⟨fun m => by
      obtain ⟨_, v, rfl⟩ := mem_image.mp m; exact (fQ v).2, fun m =>
      let ⟨v, hv, e⟩ := mem_image.mp (e2.symm ▸ h12 m)
      mem_image.mpr ⟨v, gQ ⟨hv, by rwa [e]⟩, e⟩⟩
    have pX : p ∈ K'.faces \ Ke' := mem_sdiff.mpr ⟨hamb.1.2 _ (mem_sdiff.mp p2).1 p
      (filter_subset _ _) (nonempty_of_ne_empty fun h0 => (K.nonempty_of_mem ρ₁
        (mem_sdiff.mp h1).1).ne_empty (by rw [← ei, h0, image_empty])),
      fun h => (mem_sdiff.mp h1).2 (ei ▸ (fQ h).2)⟩
    have hs := hg' p pX (pick ρ₂) p2 (filter_subset _ _)
    simp only [ω', ei, e2, mul_assoc] at hs ⊢
    exact uj (if s1 : pick ρ₁ ⊆ p then if s2 : p ⊆ pick ρ₁ then
        by simp [sQ s1 s2] else fy (hdiff pX p1 (ei.trans e1.symm) s2)
      else hdiff p1 pX (e1.trans ei.symm) s1) hs
  by_cases hxy_ab : ({x, y} : Finset W) = {q a, q b}
  · have sab : ∀ σ ∈ Ke', σ ⊆ {a, b} := fun σ hσ z hz =>
      (mem_insert.mp (hxy_ab ▸ hxy_of hσ hz)).elim (fun h => by simp [qab (Or.inl rfl) h])
        fun h => by simp [qab (Or.inr rfl) (mem_singleton.mp h)]
    obtain ⟨g', hg'⟩ := n9 hC' hamb (fun σ h => jz r₁ (hamb.1.1 σ (fQ h).1) (sab σ h))
      (eq_empty_iff_forall_notMem.mpr fun e he => let ⟨eK, e2, eKe, nb⟩ := z9.mp he
        nb (gQ ⟨eK, T₁, hT₁bd, (eq_of_subset_of_card_le (sab e eKe)
          (by rw [e2, card_pair hab])).trans_subset (by simp [T₁, insert_subset_iff])⟩)) hω'
    exact hdesc ((g' T₁)⁻¹ * g' T₂) g' (hg'.subBot Subset.rfl) (Subgroup.mem_zpowers _)
  suffices IsGaugeCyclic (K'.faces \ Ke') ω' by
    obtain ⟨γ, g', hg'⟩ := this
    obtain ⟨c, hc, hnc⟩ : ∃ c, (c = a ∨ c = b) ∧ ({c} : Finset V) ∉ Ke' := by_contra fun h => by
      push Not at h
      exact hxy_ab (eq_of_subset_of_card_le (insert_subset_iff.mpr
        ⟨hxy_of (h a (Or.inl rfl)) (mem_singleton_self a),
          singleton_subset_iff.mpr (hxy_of (h b (Or.inr rfl)) (mem_singleton_self b))⟩)
        (by rw [card_pair fun e => hab (qab (Or.inr rfl) e), card_pair hxy])).symm
    have c1 : ({c} : Finset V) ⊆ T₁ := by rcases hc with rfl | rfl <;> simp [T₁]
    have c2 : ({c} : Finset V) ⊆ T₂ := by rcases hc with rfl | rfl <;> simp [T₂]
    have cX := mem_sdiff.mpr ⟨hamb.1.2 T₁ T₁K {c} c1 (singleton_nonempty c), hnc⟩
    have a1 := hg' _ cX T₁ T₁X c1; have a2 := hg' _ cX T₂ T₂X c2
    refine hdesc γ g' hg' ?_
    rw [show (g' T₁)⁻¹ * g' T₂ = ((g' {c})⁻¹ * ω' {c} T₁ * g' T₁)⁻¹ *
      ((g' {c})⁻¹ * ω' {c} T₂ * g' T₂) by simp only [ω', hTi]; group]
    exact (Subgroup.zpowers γ).mul_mem ((Subgroup.zpowers γ).inv_mem a1) a2
  have hpick : ∀ w : W, w ≠ q r₁ → ∃ u : V, ∀ v, q v = w → v = u := fun w hw =>
    (em (∃ u, q u = w)).elim (fun ⟨u, hu⟩ => ⟨u, fun v hv => (hqinj v u
      (hv.trans hu.symm)).resolve_right fun r => hw (hv.symm.trans (hqr_iff.mpr
        (r.imp And.left And.left)))⟩) fun h => ⟨a, fun v hv => (h ⟨v, hv⟩).elim⟩
  by_cases hr : q r₁ ∈ ({x, y} : Finset W)
  · obtain ⟨z₀, hz₀, heq⟩ : ∃ z₀, z₀ ≠ q r₁ ∧ ({x, y} : Finset W) = {z₀, q r₁} :=
      (mem_insert.mp hr).elim (fun h => ⟨y, h ▸ hxy.symm, by rw [h, pair_comm]⟩)
        fun h => ⟨x, mem_singleton.mp h ▸ hxy, by rw [mem_singleton.mp h]⟩
    obtain ⟨u', hu'⟩ := hpick z₀ hz₀
    have hKe' : Ke' ⊆ triangleCycleFaces u' r₁ r₂ := fun σ hσ => by
      have sK := (fQ hσ).1; have ne := hamb.1.1 σ sK
      have mem : ∀ {v}, v ∈ σ → v = u' ∨ v = r₁ ∨ v = r₂ := fun hv =>
        (mem_insert.mp (heq ▸ hxy_of hσ hv)).imp (hu' _ ·) (hqr_iff.mp <| mem_singleton.mp ·)
      by_cases h1 : r₁ ∈ σ
      · refine jz r₂ ne fun v m => ?_
        rcases mem m with rfl | rfl | rfl
        exacts [mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), (hnob sK h1 m).elim]
      · have h := jz r₁ ne (a := r₂) (b := u') fun v m => by
          rcases mem m with rfl | rfl | rfl
          exacts [mem_insert_of_mem (mem_singleton_self _), (h1 m).elim, mem_insert_self _ _]
        rwa [← f9 r₁ r₂ u', ← f9 u' r₁ r₂] at h
    refine rq hC' hamb hKe' ?_ hω'
    have hme : ∀ {e}, e ∈ z7 K'.faces Ke' → e = {u', r₁} ∨ e = {r₂, u'} := fun he => by
      obtain ⟨eK, e2, eKe, _⟩ := z9.mp he
      rcases by simpa using f4 (hKe' eKe) e2 with h | h | h
      exacts [Or.inl h, (hnr₁₂ (h ▸ eK)).elim, Or.inr h]
    by_cases h1 : ({u', r₁} : Finset V) ∈ z7 K'.faces Ke'
    · refine (card_le_card (t := {{u', r₁}}) fun e he => mem_singleton.mpr
        ((hme he).resolve_right fun h => (z9.mp h1).2.2.2
          (gQ ⟨(z9.mp h1).1, T₁, hT₁bd, ?_⟩))).trans (by simp)
      have m2 : ({u', r₂} : Finset V) ∈ K'.faces := pair_comm r₂ u' ▸ h ▸ (z9.mp he).1
      rcases hcommon u' (z9.mp h1).1 m2 with rfl | rfl <;> simp [T₁, insert_subset_iff]
    · exact (card_le_card (t := {{r₂, u'}}) fun e he => mem_singleton.mpr
        ((hme he).resolve_left fun h => h1 (h ▸ he))).trans (by simp)
  · obtain ⟨u', hu'⟩ := hpick x fun h => hr (by simp [h])
    obtain ⟨v', hv'⟩ := hpick y fun h => hr (by simp [h])
    have hs : ∀ σ ∈ Ke', σ ⊆ {u', v'} := fun σ hσ v hv => (mem_insert.mp (hxy_of hσ hv)).elim
      (fun h => by simp [hu' v h]) fun h => by simp [hv' v (mem_singleton.mp h)]
    exact rq hC' hamb (fun σ h => jz r₁ (hamb.1.1 σ (fQ h).1) (hs σ h))
      ((card_le_card (t := {{u', v'}}) fun e h => mem_singleton.mpr (eq_of_subset_of_card_le
        (hs e (z9.mp h).2.2.1) ((z9.mp h).2.1 ▸ card_le_two))).trans
        (by simp)) hω'

section Topology

open Finset Metric
private abbrev ai (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev aq (d : ℕ) : Set (ai d) := Metric.closedBall 0 1
private abbrev ao (d : ℕ) : Set (ai d) := sphere 0 1
private noncomputable def w6 (x y z : ℝ) : ai 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]
private lemma y6 {u v : ai 3} (a : u 0 = v 0) (b : u 1 = v 1) (c : u 2 = v 2) : u = v :=
  PiLp.ext fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
@[simp] private lemma mk3_0 (x y z : ℝ) : w6 x y z 0 = x := rfl
@[simp] private lemma mk3_1 (x y z : ℝ) : w6 x y z 1 = y := rfl
@[simp] private lemma mk3_2 (x y z : ℝ) : w6 x y z 2 = z := rfl
private lemma vj {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun a => w6 (f a) (g a) (h a) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp <|
    continuous_pi fun | ⟨0, _⟩ => hf | ⟨1, _⟩ => hg | ⟨2, _⟩ => hh
private def y1 {V : Type*} (s : Finset V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∀ v, x v ≠ 0 → v ∈ s) ∧ ∑ v ∈ s, x v = 1}
private def z6 {V : Type*} (C : Finset (Finset V)) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∃ s ∈ C, (∀ v, x v ≠ 0 → v ∈ s) ∧ ∑ v ∈ s, x v = 1}
private lemma sz {V : Type*} (K : FinSimplicialComplex V) :
    geomRealization K = z6 K.faces := rfl
private lemma pq {V : Type*} (C : Finset (Finset V)) :
    z6 C = ⋃ s ∈ C, y1 s := by
  ext; exact ⟨fun ⟨a, s, b, c, d⟩ => Set.mem_iUnion₂.mpr ⟨s, b, a, c, d⟩,
    fun h => let ⟨s, b, a, c, d⟩ := Set.mem_iUnion₂.mp h; ⟨a, s, b, c, d⟩⟩
private lemma ww {V : Type*} {C₁ C₂ : Finset (Finset V)} (h : C₁ ⊆ C₂) :
    z6 C₁ ⊆ z6 C₂ := fun _ ⟨h1, s, hs, h2, h3⟩ => ⟨h1, s, h hs, h2, h3⟩
private lemma v6 {V : Type*} {s : Finset V} {x : V → ℝ}
    (hx : x ∈ y1 s) {v : V} (hv : v ∉ s) : x v = 0 := by_contra fun h => hv (hx.2.1 v h)
private lemma sj {V : Type*} {s : Finset V} {x : V → ℝ}
    (hx : x ∈ y1 s) : s.Nonempty :=
  nonempty_iff_ne_empty.mpr fun h => by have := hx.2.2; simp [h] at this
private lemma f7 {V : Type*} {s t : Finset V} {x : V → ℝ}
    (hx : x ∈ y1 s) (ht : ∀ v, x v ≠ 0 → v ∈ t) : x ∈ y1 t := by
  classical
  have hs {u} (h : s ∩ t ⊆ u) : ∑ v ∈ s ∩ t, x v = ∑ v ∈ u, x v :=
    sum_subset h fun v _ hv => by_contra fun hn => hv (mem_inter.mpr ⟨hx.2.1 v hn, ht v hn⟩)
  exact ⟨hx.1, ht, (hs inter_subset_right).symm.trans ((hs inter_subset_left).trans hx.2.2)⟩
private lemma vx {V : Type*} [DecidableEq V] {s : Finset V} {w : V} {x : V → ℝ} :
    x ∈ y1 (s.erase w) ↔ x ∈ y1 s ∧ x w = 0 :=
  ⟨fun h => ⟨f7 h fun v hv => mem_of_mem_erase (h.2.1 v hv), v6 h (notMem_erase w s)⟩,
   fun ⟨h, hw⟩ => f7 h fun v hv => mem_erase.mpr ⟨fun e => hv (e ▸ hw), h.2.1 v hv⟩⟩
private lemma kx {V : Type*} [DecidableEq V] (s : Finset V) :
    y2 (s.powerset.erase ∅) :=
  ⟨fun _ ht => nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1, fun _ ht _ hrt hr =>
    mem_erase.mpr ⟨hr.ne_empty, mem_powerset.mpr (hrt.trans (mem_powerset.mp (mem_erase.mp ht).2))⟩⟩
private lemma j8 {V : Type*} [DecidableEq V] (s : Finset V) :
    z6 (s.powerset.erase ∅) = y1 s := Set.ext fun _ =>
  ⟨fun ⟨h1, _, ht, h2, h3⟩ => f7 ⟨h1, h2, h3⟩ fun v hv =>
    mem_powerset.mp (mem_erase.mp ht).2 (h2 v hv),
   fun hx => ⟨hx.1, s, mem_erase.mpr ⟨(sj hx).ne_empty, by simp⟩, hx.2.1, hx.2.2⟩⟩
private lemma ee {V : Type*} [DecidableEq V] (C₁ C₂ : Finset (Finset V)) :
    z6 (C₁ ∪ C₂) = z6 C₁ ∪ z6 C₂ := by
  ext; simp only [pq, Set.mem_union, Set.mem_iUnion, mem_union, exists_prop]
  exact ⟨fun ⟨s, h, g⟩ => h.elim (fun m => .inl ⟨s, m, g⟩) (fun m => .inr ⟨s, m, g⟩),
    fun h => h.elim (fun ⟨s, m, g⟩ => ⟨s, .inl m, g⟩) (fun ⟨s, m, g⟩ => ⟨s, .inr m, g⟩)⟩
private lemma eg {V : Type*} [DecidableEq V] {C₁ C₂ : Finset (Finset V)}
    (h₁ : y2 C₁) (h₂ : y2 C₂) :
    z6 (C₁ ∩ C₂) = z6 C₁ ∩ z6 C₂ := Set.Subset.antisymm
  (fun _ hx => ⟨ww inter_subset_left hx, ww inter_subset_right hx⟩)
  fun _ ⟨⟨h1, s₁, hs₁, sp₁, sm₁⟩, ⟨_, s₂, hs₂, sp₂, _⟩⟩ =>
    have hx := f7 ⟨h1, sp₁, sm₁⟩ fun v hv => mem_inter.mpr ⟨sp₁ v hv, sp₂ v hv⟩
    have hne := sj hx
    ⟨h1, s₁ ∩ s₂, mem_inter.mpr ⟨h₁.2 s₁ hs₁ _ inter_subset_left hne,
      h₂.2 s₂ hs₂ _ inter_subset_right hne⟩, hx.2.1, hx.2.2⟩
private lemma zz {V : Type*} (s : Finset V) : IsClosed (y1 s) := by
  simpa only [y1, Set.ofPred_and, Set.ofPred_forall, not_imp_comm] using
    (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
      ((isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const).inter
        (isClosed_eq (continuous_finsetSum s fun v _ => continuous_apply v) continuous_const))
private lemma i0 {V : Type*} (s : Finset V) : IsCompact (y1 s) := by
  classical
  refine (isCompact_univ_pi fun v => isCompact_Icc (a := (0 : ℝ))
    (b := if v ∈ s then 1 else 0)).of_isClosed_subset (zz s) fun x hx v _ =>
    ⟨hx.1 v, ?_⟩
  split_ifs with hv
  · exact (single_le_sum (fun u _ => hx.1 u) hv).trans hx.2.2.le
  · exact (v6 hx hv).le
private lemma nw {V : Type*} (C : Finset (Finset V)) : IsClosed (z6 C) :=
  pq C ▸ C.finite_toSet.isClosed_biUnion fun s _ => zz s
private lemma uz {V : Type*} (C : Finset (Finset V)) : IsCompact (z6 C) :=
  pq C ▸ C.finite_toSet.isCompact_biUnion fun s _ => i0 s
private lemma r6 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {f : X → Y} (hA : IsClosed A) (hB : IsClosed B)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : ContinuousOn f (A ∪ B) :=
  continuousOn_iff_isClosed.mpr fun F hF => let ⟨S, hS, eS⟩ := continuousOn_iff_isClosed.mp hfA F hF
    let ⟨T, hT, eT⟩ := continuousOn_iff_isClosed.mp hfB F hF
    ⟨S ∩ A ∪ T ∩ B, (hS.inter hA).union (hT.inter hB), by
      rw [Set.inter_union_distrib_left, eS, eT]
      ext x; by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [a, b]⟩
private noncomputable def xq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {A : Set X} {B : Set Y} (hA : IsCompact A) (f : A → B)
    (hf : Continuous f) (hbij : Function.Bijective f) : A ≃ₜ B :=
  have := isCompact_iff_compactSpace.mp hA
  hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
private lemma n5 {d : ℕ} (u : aq d) : ‖(u : ai d)‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp u.2
private lemma zj {d : ℕ} (q : ao d) : ‖(q : ai d)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp q.2
private lemma ky {d : ℕ} (q : ao d) : (q : ai d) ≠ 0 :=
  fun h => by simpa [h] using zj q
private noncomputable def w4 {d : ℕ} {u : ai d} (hu : u ≠ 0) : ao d :=
  ⟨‖u‖⁻¹ • u, by simp [ao, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩
private lemma zy {d : ℕ} {u : ai d} (hu : u ≠ 0) :
    ‖u‖ • (w4 hu : ai d) = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
private lemma k7 {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (q : ao d) :
    ‖r • (q : ai d)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, zj q, mul_one]
private lemma kj {d : ℕ} {u : ai d} (hu : u ≠ 0) {r : ℝ} (hr : 0 < r) (q : ao d)
    (he : u = r • (q : ai d)) : w4 hu = q :=
  xQ (by change ‖u‖⁻¹ • u = q.1; rw [he, k7 hr.le q, inv_smul_smul₀ hr.ne'])
private lemma b4 {d : ℕ} {u : ai d} (hu : u ≠ 0) (h1 : ‖u‖ = 1) :
    w4 hu = ⟨u, mem_sphere_zero_iff_norm.mpr h1⟩ :=
  kj hu one_pos ⟨u, mem_sphere_zero_iff_norm.mpr h1⟩ (one_smul ℝ u).symm
private lemma r7 {d : ℕ} (g : ao d → ai d) (hg : Continuous g)
    {M : ℝ} (hM : 0 < M) (hb : ∀ q, ‖g q‖ ≤ M) :
    Continuous fun u : ai d => if hu : u = 0 then 0 else ‖u‖ • g (w4 hu) :=
  continuous_iff_continuousAt.mpr fun u => if hu : u = 0 then by
    subst hu; exact continuousAt_iff.mpr fun ε hε => ⟨ε / M, div_pos hε hM, fun y hy => by
      simp only [dist_zero_right, ↓reduceDIte] at hy ⊢; split_ifs; · simp [hε]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
      exact (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg y)).trans_lt ((lt_div_iff₀ hM).mp hy)⟩
  else (continuousOn_iff_continuous_domRestrict.mpr
    (((continuous_norm.comp (continuous_subtype_val (p := (· ≠ (0 : ai d))))).smul
      (hg.comp ((((continuous_norm.comp continuous_subtype_val).inv₀
        fun y => norm_ne_zero_iff.mpr y.2).smul continuous_subtype_val).subtype_mk _))).congr
      fun y => by dsimp only [Set.domRestrict]; rw [dif_neg y.2]; rfl)).continuousAt
    (isOpen_ne.mem_nhds hu)
private lemma sw {d : ℕ} (hd : 1 ≤ d) (μ : ai d → ℝ)
    (hcont : Continuous μ) (hhom : ∀ (t : ℝ) (x : ai d), 0 ≤ t → μ (t • x) = t * μ x)
    (hpos : ∀ x : ai d, x ≠ 0 → 0 < μ x) :
    ∃ f : {x : ai d | μ x ≤ 1} ≃ₜ aq d, ∀ x, ‖(f x : ai d)‖ = μ x.1 := by
  have h0 : μ 0 = 0 := by simpa using hhom 0 0
  have hsne : (ao d).Nonempty := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp [ao]⟩
  let fμ (q : ao d) : ℝ := μ q.1
  have cf : Continuous fμ := hcont.comp continuous_subtype_val
  obtain ⟨q₁, hq₁, hmin⟩ := (isCompact_sphere (0 : ai d) 1).exists_isMinOn hsne hcont.continuousOn
  obtain ⟨q₂, hq₂, hmax⟩ := (isCompact_sphere (0 : ai d) 1).exists_isMaxOn hsne hcont.continuousOn
  have hqp (q : ao d) : 0 < fμ q := hpos q.1 (ky q)
  have hqi (q) := inv_pos.mpr (hqp q)
  let sc (f : ao d → ℝ) (u : ai d) : ai d := if hu : u = 0 then 0 else (‖u‖ * f (w4 hu)) • (w4 hu).1
  have hsc {f : ao d → ℝ} {M} (hf : Continuous f) (fp : ∀ q, 0 < f q) (hM : 0 < M)
      (fb : ∀ q, f q ≤ M) : Continuous (sc f) :=
    (r7 _ (hf.smul continuous_subtype_val) hM fun q =>
      (k7 (fp q).le q).trans_le (fb q)).congr fun u => by
        by_cases hu : u = 0 <;> simp [sc, hu, smul_smul]
  have hinv {f g : ao d → ℝ} (fp : ∀ q, 0 < f q) (hfg : ∀ q, f q * g q = 1) (u) :
      sc g (sc f u) = u := by
    by_cases hu : u = 0; · simp [sc, hu]
    have hr := mul_pos (norm_pos_iff.mpr hu) (fp (w4 hu))
    have hne := smul_ne_zero hr.ne' (ky (w4 hu))
    simp [sc, hu, hne, kj hne hr _ rfl, k7 hr.le, mul_assoc, hfg, zy]
  have hfn (u) : ‖sc fμ u‖ = μ u := by
    by_cases hu : u = 0; · simp [sc, hu, h0]
    dsimp only [sc]; rw [dif_neg hu, k7 (mul_nonneg (norm_nonneg u) (hqp _).le),
      ← hhom _ _ (norm_nonneg u), zy]
  have hgn (u) : μ (sc fμ⁻¹ u) = ‖u‖ := by
    by_cases hu : u = 0; · simp [sc, hu, h0]
    simp [sc, hu, fμ, hhom _ _ (mul_nonneg (norm_nonneg u) (hqi _).le), mul_assoc,
      inv_mul_cancel₀ (hqp _).ne']
  exact ⟨⟨⟨fun x => ⟨sc fμ x.1, mem_closedBall_zero_iff.mpr ((hfn x.1).trans_le x.2)⟩,
      fun y => ⟨sc fμ⁻¹ y.1, (hgn y.1).trans_le (n5 y)⟩,
      fun x => xQ (hinv hqp (fun q => mul_inv_cancel₀ (hqp q).ne') x.1),
      fun y => xQ (hinv hqi (fun q => inv_mul_cancel₀ (hqp q).ne') y.1)⟩,
    ((hsc cf hqp (hqp ⟨q₂, hq₂⟩) fun q => hmax q.2).comp continuous_subtype_val).subtype_mk _,
    ((hsc (cf.inv₀ fun q => (hqp q).ne') hqi (hqi ⟨q₁, hq₁⟩) fun q =>
      inv_anti₀ (hqp ⟨q₁, hq₁⟩) (hmin q.2)).comp continuous_subtype_val).subtype_mk _⟩,
    fun x => hfn x.1⟩
private def v7 {V : Type*} (C F : Finset (Finset V)) : Prop :=
  y2 C ∧ (∀ r, (∃ t ∈ F, r.Nonempty ∧ r ⊆ t) → r ∈ C) ∧ ∃ φ : z6 C ≃ₜ aq 3,
      ∀ x : z6 C, ‖(φ x : ai 3)‖ = 1 ↔ x.1 ∈ ⋃ s ∈ F, y1 s
private lemma cw {V : Type*} [DecidableEq V] {F C : Finset (Finset V)} :
    q9 F ⊆ C ↔ ∀ r, (∃ t ∈ F, r.Nonempty ∧ r ⊆ t) → r ∈ C := by
  simp only [subset_iff, q9, mem_biUnion, mem_erase, mem_powerset, nonempty_iff_ne_empty]
private lemma v5 {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {x : V → ℝ} :
    x ∈ z6 (q9 F) ↔ ∃ s ∈ F, x ∈ y1 s :=
  ⟨fun ⟨h1, _, ht, h2, h3⟩ => let ⟨s, hs, hts⟩ := mem_biUnion.mp ht
    ⟨s, hs, f7 ⟨h1, h2, h3⟩ fun v hv =>
      mem_powerset.mp (mem_erase.mp hts).2 (h2 v hv)⟩,
   fun ⟨s, hs, hx⟩ => ⟨hx.1, s, mem_biUnion.mpr
     ⟨s, hs, mem_erase.mpr ⟨(sj hx).ne_empty, by simp⟩⟩, hx.2.1, hx.2.2⟩⟩
private lemma fz {V : Type*} [DecidableEq V] {C F : Finset (Finset V)} :
    v7 C F ↔ y2 C ∧ q9 F ⊆ C ∧ ∃ φ : z6 C ≃ₜ aq 3,
        ∀ x : z6 C, ‖(φ x : ai 3)‖ = 1 ↔ x.1 ∈ z6 (q9 F) := by
  simp only [v7, cw, Set.mem_iUnion, exists_prop, ← v5]
private lemma eh {V : Type*} {S : Finset V} (hS : S.Nonempty) :
    Continuous fun y : V → ℝ => S.inf' hS y := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [inf'_singleton] using continuous_apply a
  | cons a _ _ ht ih => simpa only [inf'_cons ht] using (continuous_apply a).inf ih
private lemma ej {V : Type*} {S : Finset V} (hS : S.Nonempty) {f g : V → ℝ} {c : ℝ}
    (h : ∀ u ∈ S, f u = g u + c) : S.inf' hS f = S.inf' hS g + c :=
  le_antisymm (let ⟨w, hw, e⟩ := exists_mem_eq_inf' hS g
    (inf'_le f hw).trans_eq ((h w hw).trans (by rw [e])))
    (le_inf' hS _ fun u hu => by rw [h u hu]; exact add_le_add_left (inf'_le g hu) c)
private lemma kw {V : Type*} {S : Finset V} (hS : S.Nonempty) {y : V → ℝ}
    (hnn : ∀ u ∈ S, 0 ≤ y u) : (S.card : ℝ) * S.inf' hS y = 0 ↔ ∃ u ∈ S, y u = 0 := by
  rw [mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr hS.card_pos.ne')]
  exact ⟨fun h => let ⟨u, hu, e⟩ := exists_mem_eq_inf' hS y; ⟨u, hu, e.symm.trans h⟩,
    fun ⟨u, hu, h0⟩ => le_antisymm ((inf'_le y hu).trans h0.le) (le_inf' hS _ hnn)⟩
private lemma rk {V : Type*} [DecidableEq V] {a b c d : V}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ({a, b, c, d} : Finset V).erase a = {b, c, d} ∧ ({a, b, c, d} : Finset V).erase b = {a, c, d} ∧
    ({a, b, c, d} : Finset V).erase c = {a, b, d} ∧ ({a, b, c, d} : Finset V).erase d = {a, b, c} :=
  ⟨erase_insert (by simp [ab, ac, ad]),
   by rw [insert_comm a b, erase_insert (by simp [ab.symm, bc, bd])],
   by rw [insert_comm b c, insert_comm a c, erase_insert (by simp [ac.symm, bc.symm, cd])],
   by rw [Finset.pair_comm c d, insert_comm b d, insert_comm a d,
          erase_insert (by simp [ad.symm, bd.symm, cd.symm])]⟩
private lemma i3 {V : Type*} [DecidableEq V] {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    v7 (({v₀, v₁, v₂, v₃} : Finset V).powerset.erase ∅)
      {{v₁, v₂, v₃}, {v₀, v₂, v₃}, {v₀, v₁, v₃}, {v₀, v₁, v₂}} := by
  set s : Finset V := {v₀, v₁, v₂, v₃}
  let μ (u : ai 3) : ℝ :=
    max (max (-u 0 - u 1 - u 2) (-u 0 + u 1 + u 2)) (max (u 0 - u 1 + u 2) (u 0 + u 1 - u 2))
  have hμc : Continuous μ := by
    have p (i : Fin 3) : Continuous fun u : ai 3 => u i :=
      (continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
    have q0 := p 0; have q1 := p 1; have q2 := p 2
    exact (((q0.neg.sub q1).sub q2).max ((q0.neg.add q1).add q2)).max
      (((q0.sub q1).add q2).max ((q0.add q1).sub q2))
  obtain ⟨gH, hgH⟩ := sw (d := 3) (Nat.zero_lt_succ 2) μ hμc (fun t u ht => by
      simp only [μ, PiLp.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ht]; congr 2 <;> ring)
    (fun u hu => by_contra fun h => hu <| by
      simp only [μ, not_lt, max_le_iff] at h
      ext ⟨i, hi⟩; rcases i with _ | _ | _ | i <;> simp <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2])
  let aff (x : V → ℝ) : ai 3 :=
    w6 (x v₀ + x v₁ - x v₂ - x v₃) (x v₀ - x v₁ + x v₂ - x v₃) (x v₀ - x v₁ - x v₂ + x v₃)
  have hs4 (x : V → ℝ) : ∑ v ∈ s, x v = x v₀ + x v₁ + x v₂ + x v₃ := by
    rw [sum_insert (by simp [h01, h02, h03]), sum_insert (by simp [h12, h13]), sum_pair h23]; ring
  have hμa {x} (hx : x ∈ y1 s) :
      μ (aff x) = max (max (1 - 4 * x v₀) (1 - 4 * x v₁)) (max (1 - 4 * x v₂) (1 - 4 * x v₃)) := by
    have := (hs4 x).symm.trans hx.2.2; dsimp [μ, aff, w6]; congr 2 <;> linarith
  let unA (u : ai 3) (v : V) : ℝ := if v = v₀ then (1 + u 0 + u 1 + u 2) / 4
    else if v = v₁ then (1 + u 0 - u 1 - u 2) / 4 else if v = v₂ then (1 - u 0 + u 1 - u 2) / 4
    else if v = v₃ then (1 - u 0 - u 1 + u 2) / 4 else 0
  let A (x : z6 (s.powerset.erase ∅)) : {u : ai 3 | μ u ≤ 1} := ⟨aff x.1, by
    have hx : x.1 ∈ y1 s := j8 s ▸ x.2
    simp only [Set.mem_ofPred, hμa hx, max_le_iff]
    exact ⟨⟨by linarith [hx.1 v₀], by linarith [hx.1 v₁]⟩, by linarith [hx.1 v₂],
      by linarith [hx.1 v₃]⟩⟩
  have hleft {z} (hz : z ∈ y1 s) : unA (aff z) = z := funext fun v => by
    have := (hs4 z).symm.trans hz.2.2; dsimp [unA, aff, w6]; split_ifs with c0 c1 c2 c3 <;>
      first | (subst v; linarith) | exact (v6 hz (by simp [s, c0, c1, c2, c3])).symm
  have hbij : Function.Bijective A := ⟨fun x y h => xQ <| (hleft (j8 s ▸ x.2)).symm.trans
      ((congrArg (unA ∘ Subtype.val) h).trans (hleft (j8 s ▸ y.2))), fun u => by
      have hu := u.2; simp only [Set.mem_ofPred, μ, max_le_iff] at hu
      have hx : unA u.1 ∈ y1 s :=
        ⟨fun _ => by dsimp [unA]; split_ifs <;> linarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2],
         fun _ hv => by dsimp [unA] at hv; split_ifs at hv <;> simp_all [s],
         by simp only [hs4, unA, ↓reduceIte, h01.symm, h02.symm, h12.symm, h03.symm, h13.symm,
              h23.symm]; ring⟩
      have r0 : unA u.1 v₀ = (1 + u.1 0 + u.1 1 + u.1 2) / 4 := if_pos rfl
      have r1 : unA u.1 v₁ = (1 + u.1 0 - u.1 1 - u.1 2) / 4 := by simp [unA, h01.symm]
      have r2 : unA u.1 v₂ = (1 - u.1 0 + u.1 1 - u.1 2) / 4 := by simp [unA, h02.symm, h12.symm]
      have r3 : unA u.1 v₃ = (1 - u.1 0 - u.1 1 + u.1 2) / 4 := by
        simp [unA, h03.symm, h13.symm, h23.symm]
      exact ⟨⟨_, (j8 s).symm ▸ hx⟩, xQ (y6
        (by change (aff (unA u.1)) 0 = _; dsimp only [aff]; rw [mk3_0, r0, r1, r2, r3]; ring)
        (by change (aff (unA u.1)) 1 = _; dsimp only [aff]; rw [mk3_1, r0, r1, r2, r3]; ring)
        (by change (aff (unA u.1)) 2 = _; dsimp only [aff]; rw [mk3_2, r0, r1, r2, r3]; ring))⟩⟩
  have hcA : Continuous aff := let p (v : V) : Continuous fun x : V → ℝ => x v := continuous_apply v
    vj ((((p v₀).add (p v₁)).sub (p v₂)).sub (p v₃))
      ((((p v₀).sub (p v₁)).add (p v₂)).sub (p v₃)) ((((p v₀).sub (p v₁)).sub (p v₂)).add (p v₃))
  obtain ⟨e0, e1, e2, e3⟩ := rk h01 h02 h03 h12 h13 h23
  refine ⟨kx s, fun r ⟨t, ht, hr, hrt⟩ => mem_erase.mpr ⟨hr.ne_empty,
    mem_powerset.mpr <| hrt.trans <| by
      simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;>
        ((first | rw [← e0] | rw [← e1] | rw [← e2] | rw [← e3]); exact erase_subset _ _)⟩,
    (xq (uz _) A ((hcA.comp continuous_subtype_val).subtype_mk _) hbij).trans gH, fun x => ?_⟩
  have hx : x.1 ∈ y1 s := j8 s ▸ x.2
  have hb (v) : 1 - 4 * x.1 v ≤ 1 := by linarith [hx.1 v]
  have hm {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : max a b = 1 ↔ a = 1 ∨ b = 1 :=
    ⟨fun e => (max_choice a b).imp (·.symm.trans e) (·.symm.trans e),
     fun o => le_antisymm (max_le ha hb) (o.elim (· ▸ le_max_left _ _) (· ▸ le_max_right _ _))⟩
  change ‖(gH (A x)).1‖ = 1 ↔ _; rw [hgH, hμa hx, hm (max_le (hb v₀) (hb v₁))
    (max_le (hb v₂) (hb v₃)), hm (hb v₀) (hb v₁), hm (hb v₂) (hb v₃)]
  simp only [show ∀ v, 1 - 4 * x.1 v = 1 ↔ x.1 v = 0 from fun _ => ⟨by intro; linarith,
      by intro; linarith⟩, Set.mem_iUnion, mem_insert, mem_singleton, exists_prop,
    exists_eq_or_imp, exists_eq_left, or_assoc]
  rw [← e0, ← e1, ← e2, ← e3]; dsimp only [s] at hx; simp only [vx, hx, true_and]
private lemma ek {V : Type*} [DecidableEq V]
    {C F F0 F' : Finset (Finset V)} {SA SB s : Finset V}
    (hCF : v7 C F) (hA : SA.Nonempty) (hB : SB.Nonempty)
    (hdj : Disjoint SA SB) (hs : s = SA ∪ SB) (hF0 : F0 ⊆ F)
    (hB_mem : ∀ u ∈ SB, s.erase u ∈ F)
    (hF_cov : ∀ t ∈ F, t ∈ F0 ∨ ∃ u ∈ SB, t = s.erase u)
    (hF' : ∀ t, t ∈ F' ↔ t ∈ F0 ∨ ∃ u ∈ SA, t = s.erase u)
    (hint : z6 C ∩ y1 s = ⋃ u ∈ SB, y1 (s.erase u))
    (hno : ∀ t ∈ F0, ¬ SA ⊆ t) : v7 (C ∪ s.powerset.erase ∅) F' := by
  obtain ⟨hfs, hFC, φ, hφbd⟩ := (fz (C := C) (F := F)).mp hCF
  classical
  let cA := (SA.card : ℝ); let cB := (SB.card : ℝ); let RC := z6 C; let RS := y1 s
  have hcA : 0 < cA := Nat.cast_pos.mpr hA.card_pos
  have hcB : 0 < cB := Nat.cast_pos.mpr hB.card_pos
  let μA (y : V → ℝ) := cA * SA.inf' hA y; let μB (y : V → ℝ) := cB * SB.inf' hB y
  set A : Set (V → ℝ) := ⋃ u ∈ SB, y1 (s.erase u)
  let RF := z6 (q9 F); let RF0 := z6 (q9 F0)
  have hA_iff {y} : y ∈ A ↔ y ∈ RS ∧ μB y = 0 := by
    simp only [A, Set.mem_iUnion, vx]
    exact ⟨fun ⟨u, m, hy, e⟩ => ⟨hy, (kw hB fun w _ => hy.1 w).mpr ⟨u, m, e⟩⟩,
      fun ⟨hy, e⟩ => let ⟨u, m, eu⟩ := (kw hB fun w _ => hy.1 w).mp e; ⟨u, m, hy, eu⟩⟩
  have hμb {y} (hy : y ∈ RS) : 0 ≤ μA y ∧ 0 ≤ μB y ∧ μA y + μB y ≤ 1 :=
    ⟨mul_nonneg hcA.le (le_inf' hA _ fun u _ => hy.1 u),
     mul_nonneg hcB.le (le_inf' hB _ fun u _ => hy.1 u), (add_le_add
       (by simpa [sum_const] using sum_le_sum (f := fun _ => SA.inf' hA y) fun _ m => inf'_le y m)
       (by simpa [sum_const] using sum_le_sum (f := fun _ => SB.inf' hB y) fun _ m => inf'_le y m))
       |>.trans_eq (by rw [← sum_union hdj, ← hs, hy.2.2])⟩
  have hAC : A ⊆ RC := fun _ hx => (hint ▸ hx).1
  have hF0F {x} (hx : x ∈ RF0) : x ∈ RF :=
    ww (fun _ h => let ⟨t, ht, m⟩ := mem_biUnion.mp h; mem_biUnion.mpr ⟨t, hF0 ht, m⟩) hx
  have hcovF {x} (hx : x ∈ RF) : x ∈ A ∪ RF0 := let ⟨t, ht, m⟩ := v5.mp hx
    (hF_cov t ht).elim (fun h0 => .inr (v5.mpr ⟨t, h0, m⟩))
      fun ⟨u, hu, e⟩ => .inl (Set.mem_biUnion hu (e ▸ m))
  have hoff {x} (hxs : x ∈ RS) (h0 : x ∈ RF0) : μA x = 0 :=
    let ⟨t, ht, m⟩ := v5.mp h0; let ⟨u, hu, hut⟩ := not_subset.mp (hno t ht)
    (kw hA fun w _ => hxs.1 w).mpr ⟨u, hu, v6 m hut⟩
  have hAsph {x} (hx : x ∈ A) : (φ ⟨x, hAC hx⟩).1 ∈ ao 3 := mem_sphere_zero_iff_norm.mpr <|
    (hφbd _).mpr <| let ⟨u, hu, m⟩ := Set.mem_iUnion₂.mp hx; v5.mpr ⟨_, hB_mem u hu, m⟩
  let g (q : ao 3) : V → ℝ := (φ.symm ⟨q.1, sphere_subset_closedBall q.2⟩).1
  have hgφ (x : z6 C) (hq) : g ⟨(φ x).1, hq⟩ = x.1 := by simp [g]
  have hgc : Continuous g := continuous_subtype_val.comp
    (φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  let h (q : ao 3) : ℝ := if g q ∈ A then μA (g q) else 0
  have hμAc : Continuous μA := continuous_const.mul (eh hA)
  have hhc : Continuous h := continuousOn_univ.mp <| (Set.eq_univ_of_forall fun q : ao 3 =>
    hcovF ((hφbd (φ.symm ⟨q.1, sphere_subset_closedBall q.2⟩)).mp (by simp [zj q]))) ▸ r6
      ((SB.finite_toSet.isClosed_biUnion fun _ _ => zz _).preimage hgc)
      ((nw _).preimage hgc) ((hμAc.comp hgc).continuousOn.congr fun _ m => if_pos m)
      (continuousOn_const.congr fun q hq =>
        if m : g q ∈ A then (if_pos m).trans (hoff (hA_iff.mp m).1 hq) else if_neg m)
  have hhb (q) : 0 < 1 - h q / 2 ∧ 1 - h q / 2 ≤ 1 := by
    dsimp [h]; split_ifs with m; · have := hμb (hA_iff.mp m).1; constructor <;> linarith
    · norm_num
  let sh (p : V → ℝ) (d : ℝ) (u : V) :=
    if u ∈ SA then p u + d / cA else if u ∈ SB then p u - d / cB else 0
  have hB' {u} (hu : u ∈ SB) : u ∉ SA := disjoint_right.mp hdj hu
  have hsh_mem {p d} (hp : p ∈ RS) (h1 : -d ≤ μA p) (h2 : d ≤ μB p) : sh p d ∈ RS :=
    ⟨fun u => by dsimp [sh]; split_ifs with g1 g2
                 · have := (div_le_iff₀' hcA).mpr h1; rw [neg_div] at this; linarith [inf'_le p g1]
                 · linarith [inf'_le p g2, (div_le_iff₀' hcB).mpr h2]
                 · exact le_rfl,
     fun _ hu => by
       dsimp only [sh] at hu; rw [hs, mem_union]
       split_ifs at hu with g1 g2; exacts [.inl g1, .inr g2, (hu rfl).elim],
     by have := hp.2.2; rw [hs, sum_union hdj] at this ⊢
        rw [sum_congr rfl fun _ m => if_pos m, sum_congr rfl fun _ m =>
          (if_neg (hB' m)).trans (if_pos m), sum_add_distrib, sum_sub_distrib, sum_const,
          sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ hcA.ne',
          mul_div_cancel₀ _ hcB.ne']; linarith⟩
  have hsh_A (p d) : μA (sh p d) = μA p + d := by
    dsimp [μA]; rw [ej hA fun _ m => if_pos m, mul_add, mul_div_cancel₀ _ hcA.ne']
  have hsh_B (p d) : μB (sh p d) = μB p - d := by
    dsimp [μB]; rw [ej hB fun _ m => ((if_neg (hB' m)).trans (if_pos m)).trans
      (sub_eq_add_neg _ _), mul_add, mul_neg, mul_div_cancel₀ _ hcB.ne', sub_eq_add_neg]
  have hsh_inv {p} (hp : p ∈ RS) {d₁ d₂} (hd : d₁ + d₂ = 0) : sh (sh p d₁) d₂ = p :=
    funext fun _ => by
      dsimp [sh]; split_ifs <;> first | (rw [eq_neg_of_add_eq_zero_right hd]; ring) |
        exact (v6 hp (by rw [hs, mem_union, not_or]; exact ⟨‹_›, ‹_›⟩)).symm
  let proj (y : V → ℝ) := sh y (μB y)
  have hpA {y} (hy : y ∈ RS) : proj y ∈ A := hA_iff.mpr
    ⟨hsh_mem hy (by linarith [(hμb hy).1, (hμb hy).2.1]) le_rfl, by simp [proj, hsh_B]⟩
  let ind (u : ai 3) : ai 3 := if hu : u = 0 then 0 else ((1 - h (w4 hu) / 2) * ‖u‖) • (w4 hu).1
  have hind_c : Continuous ind := (r7 _
    ((continuous_const.sub (hhc.div_const 2)).smul continuous_subtype_val) one_pos
    fun q => (k7 (hhb q).1.le q).trans_le (hhb q).2).congr fun u => by
      by_cases hu : u = 0 <;> simp [ind, hu, smul_smul, mul_comm]
  let qS {y} (hy : y ∈ RS) : ao 3 := ⟨_, hAsph (hpA hy)⟩
  let raw (x : V → ℝ) : ai 3 := if hx : x ∈ RC then ind (φ ⟨x, hx⟩)
    else if hy : x ∈ RS then (1 - μA x / 2) • (qS hy).1 else 0
  have hraw_S {y} (hy : y ∈ RS) : raw y = (1 - μA y / 2) • (qS hy).1 := by
    by_cases hyC : y ∈ RC
    · have hyA : y ∈ A := hint ▸ ⟨hyC, hy⟩
      have hn1 := mem_sphere_zero_iff_norm.mp (hAsph hyA); have hu := ky ⟨_, hAsph hyA⟩
      simp only [raw, hyC, ind, hu, ↓reduceDIte, b4 hu hn1, hn1, mul_one, h, hgφ, if_pos hyA, qS]
      exact congrArg (fun z => (1 - μA y / 2) • (φ z).1) (xQ <| funext fun u => by
        dsimp only [proj, sh]; rw [(hA_iff.mp hyA).2]; split_ifs with g1 g2 <;> [simp; simp;
          exact v6 hy fun m => (mem_union.mp (hs ▸ m)).elim g1 g2])
    · simp [raw, hyC, hy]
  have hrp {y} (hy : y ∈ RS) : 0 < 1 - μA y / 2 := by have := hμb hy; linarith
  have hcov {x} : x ∈ z6 (C ∪ s.powerset.erase ∅) ↔ x ∈ RC ∨ x ∈ RS := by
    rw [ee, j8]; rfl
  let Φ (x : z6 (C ∪ s.powerset.erase ∅)) : aq 3 := ⟨raw x.1, mem_closedBall_zero_iff.mpr
    <| (hcov.mp x.2).elim (fun hx => by
      simp only [raw, hx, ↓reduceDIte, ind]; split_ifs; · simp
      rw [k7 (mul_nonneg (hhb _).1.le (norm_nonneg _))]
      exact mul_le_one₀ (hhb _).2 (norm_nonneg _) (n5 (φ _)))
      fun hx => by rw [hraw_S hx, k7 (hrp hx).le]; linarith [(hμb hx).1]⟩
  let z0 : aq 3 := ⟨0, by simp [aq]⟩
  let rPt (v : ai 3) (q : ao 3) (hb : ‖v‖ ≤ 1 - h q / 2) : z6 C :=
    φ.symm ⟨(‖v‖ / (1 - h q / 2)) • q.1, mem_closedBall_zero_iff.mpr ((k7
      (div_nonneg (norm_nonneg v) (hhb q).1.le) q).trans_le ((div_le_one (hhb q).1).mpr hb))⟩
  have hray {u : ai 3} {r : ℝ} {q : ao 3} (hr : 0 < r) (he : u = r • q.1) :
      ∃ hu : u ≠ 0, w4 hu = q ∧ ‖u‖ = r :=
    ⟨he ▸ smul_ne_zero hr.ne' (ky q), kj _ hr q he, he ▸ k7 hr.le q⟩
  let inv (v : aq 3) : V → ℝ := if hv : v.1 = 0 then (φ.symm z0).1 else let q := w4 hv
      if hle : ‖v.1‖ ≤ 1 - h q / 2 then (rPt v.1 q hle).1 else sh (g q) (2 * (1 - ‖v.1‖) - h q)
  have hli (x : z6 (C ∪ s.powerset.erase ∅)) : inv (Φ x) = x.1 := by
    by_cases hxC : x.1 ∈ RC
    · have he : (Φ x).1 = ind (φ ⟨x.1, hxC⟩) := dif_pos hxC; by_cases hu : (φ ⟨x.1, hxC⟩).1 = 0
      · rw [show inv (Φ x) = (φ.symm z0).1 from dif_pos (by simp [he, ind, hu])]
        exact congrArg Subtype.val (φ.injective (xQ
          ((congrArg Subtype.val (φ.apply_symm_apply z0)).trans hu.symm)))
      · set q := w4 hu; obtain ⟨hne, hq, hn⟩ := hray (mul_pos (hhb q).1 (norm_pos_iff.mpr hu))
          (by simp [he, ind, hu, q] : (Φ x).1 = ((1 - h q / 2) * ‖(φ ⟨x.1, hxC⟩).1‖) • q.1)
        have hle : ‖(Φ x).1‖ ≤ 1 - h (w4 hne) / 2 := by
          rw [hn, hq]; exact mul_le_of_le_one_right (hhb q).1.le (n5 (φ _))
        dsimp only [inv]; rw [dif_neg hne, dif_pos hle]
        simp [rPt, hq, hn, mul_div_cancel_left₀ _ (hhb q).1.ne', q, zy]
    · have hxs := (hcov.mp x.2).resolve_left hxC
      obtain ⟨hne, hq, hn⟩ := hray (hrp hxs) (hraw_S hxs : (Φ x).1 = _)
      have hhq : h (qS hxs) = μA x.1 + μB x.1 := by simp [h, qS, hgφ, hpA hxs, proj, hsh_A]
      have hnle : ¬ ‖(Φ x).1‖ ≤ 1 - h (w4 hne) / 2 := by
        rw [hn, hq, hhq]
        linarith [lt_of_le_of_ne (hμb hxs).2.1 fun e => hxC (hAC (hA_iff.mpr ⟨hxs, e.symm⟩))]
      have hi : inv (Φ x) = sh (g (w4 hne)) (2 * (1 - ‖(Φ x).1‖) - h (w4 hne)) := by
        dsimp only [inv]; rw [dif_neg hne, dif_neg hnle]
      rw [hi, hq, show ‖(Φ x).1‖ = _ from hn, hhq, hgφ]; exact hsh_inv hxs (by ring)
  have hbij : Function.Bijective Φ :=
    ⟨fun a b e => xQ ((hli a).symm.trans ((congrArg inv e).trans (hli b))), fun v => by
      by_cases hv : v.1 = 0
      · exact ⟨⟨_, hcov.mpr (.inl (φ.symm z0).2)⟩, xQ <| by
          change raw _ = _; dsimp only [raw]; rw [dif_pos (φ.symm z0).2, hv]; simp [ind, z0]⟩
      · set q := w4 hv; by_cases hle : ‖v.1‖ ≤ 1 - h q / 2
        · set p := rPt v.1 q hle
          obtain ⟨hpu, hqp, hnp⟩ := hray (div_pos (norm_pos_iff.mpr hv) (hhb q).1)
            (congrArg Subtype.val (φ.apply_symm_apply _) : (φ p).1 = _)
          exact ⟨⟨p.1, hcov.mpr (.inl p.2)⟩, xQ <| by
            change raw p.1 = v.1; dsimp only [raw]; rw [dif_pos p.2]; dsimp only [ind]
            rw [dif_neg hpu, hqp, hnp, mul_div_cancel₀ _ (hhb q).1.ne', zy]⟩
        · have hgA : g q ∈ A := by_contra fun hn => by
            simp [h, hn] at hle; linarith [n5 v]
          obtain ⟨hps, hmB⟩ := hA_iff.mp hgA; have hhq : h q = μA (g q) := if_pos hgA
          have hys := hsh_mem hps (d := 2 * (1 - ‖v.1‖) - h q) (by linarith [n5 v]) (by linarith)
          refine ⟨⟨_, hcov.mpr (.inr hys)⟩, xQ ((hraw_S hys).trans ?_)⟩
          rw [show 1 - μA _ / 2 = ‖v.1‖ by rw [hsh_A]; linarith, show (qS hys).1 = q.1 from
            (congrArg (fun z => (φ z).1) (xQ (hsh_inv hps (by rw [hsh_B, hmB]; ring))))
              |>.trans (by simp), zy]⟩
  have hpc : Continuous proj := continuous_pi fun v => by
    have hc : Continuous μB := continuous_const.mul (eh hB)
    dsimp [proj, sh, μB]; split_ifs
    exacts [(continuous_apply v).add (hc.div_const _), (continuous_apply v).sub (hc.div_const _),
      continuous_const]
  have hrc : ContinuousOn raw (RC ∪ RS) := r6 (nw C)
    (zz s) (continuousOn_iff_continuous_domRestrict.mpr <|
      (hind_c.comp (continuous_subtype_val.comp φ.continuous)).congr fun x => by
        dsimp only [Set.domRestrict, raw]; rw [dif_pos x.2]; rfl)
    (continuousOn_iff_continuous_domRestrict.mpr <|
      ((continuous_const.sub ((hμAc.comp continuous_subtype_val).div_const 2)).smul
        (continuous_subtype_val.comp (φ.continuous.comp
          ((hpc.comp continuous_subtype_val).subtype_mk _)))).congr fun y => (hraw_S y.2).symm)
  have hΦc : Continuous Φ :=
    (continuousOn_iff_continuous_domRestrict.mp (hrc.mono fun _ => hcov.mp)).subtype_mk _
  let ψ : z6 (C ∪ s.powerset.erase ∅) ≃ₜ aq 3 := xq (uz _) Φ hΦc hbij
  refine (fz (C := C ∪ s.powerset.erase ∅) (F := F')).mpr
    ⟨⟨fun r hr => (mem_union.mp hr).elim (hfs.1 r) ((kx s).1 r),
      fun r hr q hqr hq => (mem_union.mp hr).elim (fun m => mem_union_left _ (hfs.2 r m q hqr hq))
        fun m => mem_union_right _ ((kx s).2 r m q hqr hq)⟩,
     cw.mpr fun r ⟨t, ht, hr, hrt⟩ => ((hF' t).mp ht).elim
       (fun h0 => mem_union_left _ (cw.mp hFC r ⟨t, hF0 h0, hr, hrt⟩))
       fun ⟨u, _, e⟩ => mem_union_right _
         (mem_erase.mpr ⟨hr.ne_empty, mem_powerset.mpr (hrt.trans (e ▸ erase_subset u s))⟩),
     ψ, fun x => ?_⟩
  change ‖raw x.1‖ = 1 ↔ _; simp only [v5, hF']
  by_cases hxs : x.1 ∈ RS
  · rw [hraw_S hxs, k7 (hrp hxs).le,
      show 1 - μA x.1 / 2 = 1 ↔ μA x.1 = 0 by constructor <;> intro <;> linarith]
    exact ⟨fun hm => let ⟨u, hu, eu⟩ := (kw hA fun w _ => hxs.1 w).mp hm
        ⟨_, .inr ⟨u, hu, rfl⟩, vx.mpr ⟨hxs, eu⟩⟩,
      by rintro ⟨t, h0 | ⟨u, hu, rfl⟩, m⟩
         · exact hoff hxs (v5.mpr ⟨t, h0, m⟩)
         · exact (kw hA fun w _ => hxs.1 w).mpr ⟨u, hu, (vx.mp m).2⟩⟩
  · have hxC := (hcov.mp x.2).resolve_right hxs; have hnA : x.1 ∉ A := fun m => hxs (hA_iff.mp m).1
    dsimp only [raw]; rw [dif_pos hxC]
    simp only [show ∀ t, ¬ ((∃ u ∈ SA, t = s.erase u) ∧ x.1 ∈ y1 t)
      from fun _ ⟨⟨_, _, e⟩, m⟩ => hxs (vx.mp (e ▸ m)).1, or_and_right, or_false, ← v5]
    by_cases hu : (φ ⟨x.1, hxC⟩).1 = 0
    · exact iff_of_false (by simp [ind, hu]) fun h0 => by
        simpa [hu] using (hφbd ⟨x.1, hxC⟩).mpr (hF0F h0)
    · simp only [ind, hu, ↓reduceDIte, k7 (mul_nonneg (hhb _).1.le (norm_nonneg _))]
      exact ⟨fun _ => (hcovF ((hφbd _).mp (le_antisymm (n5 (φ _))
          (by nlinarith [hhb (w4 hu)])))).resolve_left hnA,
        fun h0 => by have hn1 := (hφbd ⟨x.1, hxC⟩).mpr (hF0F h0)
                     simp [b4 hu hn1, h, hgφ, hnA, hn1]⟩
private lemma eo {V : Type*} [DecidableEq V] {C F : Finset (Finset V)}
    (hCF : v7 C F) (hF3 : ∀ t ∈ F, t.card = 3)
    {a b c v : V} (hab : a ≠ b) (hac : a ≠ c) (hav : a ≠ v)
    (hbc : b ≠ c) (hbv : b ≠ v) (hcv : c ≠ v)
    (htF : ({a, b, c} : Finset V) ∈ F)
    (hint : C ∩ (({a, b, c, v} : Finset V).powerset.erase ∅) =
      ({a, b, c} : Finset V).powerset.erase ∅) :
    v7 (C ∪ (({a, b, c, v} : Finset V).powerset.erase ∅))
      (insert {a, b, v} (insert {a, c, v} (insert {b, c, v} (F.erase {a, b, c})))) := by
  obtain ⟨ea, eb, ec, ev⟩ := rk hab hac hav hbc hbv hcv
  exact ek (F0 := F.erase {a, b, c}) (SA := {a, b, c}) (SB := {v}) hCF
    (by simp) (by simp) (by simp [hav.symm, hbv.symm, hcv.symm]) (by ext; simp)
    (erase_subset _ F) (by simp [ev, htF])
    (fun t ht => if h : t = {a, b, c} then .inr ⟨v, by simp, h.trans ev.symm⟩
      else .inl (mem_erase.mpr ⟨h, ht⟩))
    (fun _ => by
      have r {p q s u : Prop} : p ∨ q ∨ s ∨ u → u ∨ s ∨ q ∨ p :=
        fun h => h.elim (.inr ∘ .inr ∘ .inr)
          (·.elim (.inr ∘ .inr ∘ .inl) (·.elim (.inr ∘ .inl) .inl))
      simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, ea, eb, ec]
      exact ⟨r, r⟩)
    (by rw [← j8, ← eg hCF.1 (kx _), hint, j8]; simp [ev])
    fun t ht hsub => (mem_erase.mp ht).1
      (eq_of_subset_of_card_le hsub (by rw [hF3 t (mem_of_mem_erase ht), hF3 _ htF])).symm
private lemma i4 {V : Type*} [DecidableEq V] {C F : Finset (Finset V)}
    (hCF : v7 C F)
    {a b w z : V} (hab : a ≠ b) (haw : a ≠ w) (haz : a ≠ z)
    (hbw : b ≠ w) (hbz : b ≠ z) (hwz : w ≠ z)
    (htw : ({a, b, w} : Finset V) ∈ F) (htz : ({a, b, z} : Finset V) ∈ F)
    (hint : C ∩ (({a, b, w, z} : Finset V).powerset.erase ∅) =
      (({a, b, w} : Finset V).powerset.erase ∅) ∪ (({a, b, z} : Finset V).powerset.erase ∅))
    (hno_ab : ∀ t ∈ (F.erase {a, b, w}).erase {a, b, z}, ¬ ({a, b} : Finset V) ⊆ t) :
    v7 (C ∪ (({a, b, w, z} : Finset V).powerset.erase ∅))
      (insert {a, w, z} (insert {b, w, z} ((F.erase {a, b, w}).erase {a, b, z}))) := by
  obtain ⟨ea, eb, ew, ez⟩ := rk hab haw haz hbw hbz hwz
  exact ek (F0 := (F.erase {a, b, w}).erase {a, b, z}) (SA := {a, b}) (SB := {w, z})
    hCF (by simp) (by simp) (by simp [disjoint_left, haw, haz, hbw, hbz])
    (by ext x; simp only [mem_union, mem_insert, mem_singleton, or_assoc])
    ((erase_subset _ _).trans (erase_subset _ _)) (by simp [ew, ez, htz, htw])
    (fun t ht => if h1 : t = {a, b, w} then .inr ⟨z, by simp, h1.trans ez.symm⟩
      else if h2 : t = {a, b, z} then .inr ⟨w, by simp, h2.trans ew.symm⟩
      else .inl (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, ht⟩⟩))
    (fun _ => by
      have r {p q s : Prop} : p ∨ q ∨ s → s ∨ q ∨ p :=
        fun h => h.elim (.inr ∘ .inr) (·.elim (.inr ∘ .inl) .inl)
      simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, ea, eb]
      exact ⟨r, r⟩)
    (by rw [← j8, ← eg hCF.1 (kx _), hint, ee, j8, j8]; ext
        simp [ew, ez, or_comm]) hno_ab
private lemma i5 {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : X ≃ₜ aq 3) {B : Set X} (hB : ∀ x : X, ‖(φ x : ai 3)‖ = 1 ↔ x ∈ B)
    (ψ : B ≃ₜ ao 3) :
    ∃ Φ : X ≃ₜ aq 3, ∀ x (hx : x ∈ B), (Φ x : ai 3) = (ψ ⟨x, hx⟩ : ai 3) := by
  let dir : ao 3 ≃ₜ ao 3 := xq (isCompact_sphere 0 1)
    (fun q => ψ ⟨φ.symm ⟨q.1, sphere_subset_closedBall q.2⟩, (hB _).mp (by simp [zj q])⟩)
    (ψ.continuous.comp
      ((φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _))
    ⟨fun _ _ h => xQ (congrArg (Subtype.val : aq 3 → ai 3)
      (φ.symm.injective (congrArg Subtype.val (ψ.injective h)))),
     fun r => ⟨⟨(φ (ψ.symm r).1).1, mem_sphere_zero_iff_norm.mpr ((hB _).mpr (ψ.symm r).2)⟩,
       by simp⟩⟩
  let ext (e : ao 3 ≃ₜ ao 3) (u : aq 3) : aq 3 :=
    ⟨if hu : u.1 = 0 then 0 else ‖u.1‖ • (e (w4 hu)).1, mem_closedBall_zero_iff.mpr <| by
      split_ifs; · simp
      rw [k7 (norm_nonneg _)]; exact n5 u⟩
  have hc (e : ao 3 ≃ₜ ao 3) : Continuous (ext e) :=
    ((r7 _ (continuous_subtype_val.comp e.continuous) one_pos fun q =>
      (zj (e q)).le).comp continuous_subtype_val).subtype_mk _
  have hi (e : ao 3 ≃ₜ ao 3) (u) : ext e.symm (ext e u) = u := xQ <| by
    by_cases hu : u.1 = 0; · simp [ext, hu]
    have hn := norm_pos_iff.mpr hu
    have hne := smul_ne_zero hn.ne' (ky (e (w4 hu)))
    simp [ext, hu, hne, kj hne hn (e (w4 hu)) rfl, k7 hn.le, zy]
  exact ⟨φ.trans ⟨⟨ext dir, ext dir.symm, hi dir, fun u => by simpa using hi dir.symm u⟩,
    hc dir, hc dir.symm⟩, fun x hx => by
      have hn := (hB x).mpr hx; have hu : (φ x).1 ≠ 0 := fun e => by simp [e] at hn
      change (ext dir (φ x)).1 = (ψ ⟨x, hx⟩).1
      simp only [ext, hu, ↓reduceDIte, b4 hu hn, hn, one_smul]
      exact congrArg (fun z => (ψ z).1) (xQ (φ.symm_apply_apply x))⟩
private def q6 (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
private def z5 (q : ℝ × ℝ) : ℝ := |q.1| + |q.2|
private lemma i6 (p q : ℝ × ℝ) : z5 (p + q) ≤ z5 p + z5 q := by
  dsimp [z5]; linarith [abs_add_le p.1 q.1, abs_add_le p.2 q.2]
private lemma pj (r : ℝ) (q : ℝ × ℝ) : z5 (r • q) = |r| * z5 q := by
  simp [z5, abs_mul, mul_add]
private lemma e5 {V : Type*} [Fintype V] (P : V → ℝ × ℝ) {t : Finset V} {x : V → ℝ}
    (hx : x ∈ y1 t) : z5 (∑ v, x v • P v) ≤ ∑ v ∈ t, x v * z5 (P v) := by
  rw [← sum_subset (subset_univ t) fun v _ hv => by simp [v6 hx hv]]
  exact (by dsimp [z5]; rw [Prod.fst_sum, Prod.snd_sum, sum_add_distrib]
            exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _) :
    _ ≤ ∑ v ∈ t, z5 (x v • P v)).trans_eq
    (sum_congr rfl fun v _ => by rw [pj, abs_of_nonneg (hx.1 v)])
private lemma i7 {V : Type*} [Fintype V] [DecidableEq V]
    (D : Finset (Finset V)) (hD3 : ∀ t ∈ D, t.card = 3) (P : V → ℝ × ℝ)
    (hdet : ∀ t ∈ D, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a ≠ b → a ≠ c → b ≠ c → q6 (P a) (P b) (P c) ≠ 0)
    (hsep : ∀ t₁ ∈ D, ∀ t₂ ∈ D, t₁ ≠ t₂ → ∃ nx ny c : ℝ,
      (∀ v ∈ t₁, c ≤ nx * (P v).1 + ny * (P v).2 ∧ (v ∉ t₂ → c < nx * (P v).1 + ny * (P v).2)) ∧
      (∀ v ∈ t₂, nx * (P v).1 + ny * (P v).2 ≤ c ∧ (v ∉ t₁ → nx * (P v).1 + ny * (P v).2 < c))) :
    Set.InjOn (fun x : V → ℝ => ∑ v, x v • P v) (z6 (q9 D)) := by
  set aff : (V → ℝ) → ℝ × ℝ := fun x => ∑ v, x v • P v
  have haff_t {t x} (hx : x ∈ y1 t) : aff x = ∑ v ∈ t, x v • P v :=
    (sum_subset (subset_univ _) fun v _ hv => by simp [v6 hx hv]).symm
  have hs3 {α : Type} [AddCommMonoid α] {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (f : V → α) : ∑ v ∈ ({a, b, c} : Finset V), f v = f a + f b + f c := by
    rw [sum_insert (by simp [ab, ac]), sum_pair bc, ← add_assoc]
  have hcram {a b c : V} {w₀ w₁ w₂ : ℝ} {q : ℝ × ℝ} (hd : q6 (P a) (P b) (P c) ≠ 0)
      (hw : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • P a + w₁ • P b + w₂ • P c) :
      q6 (P b) (P c) q / q6 (P a) (P b) (P c) = w₀ ∧ q6 (P c) (P a) q / q6 (P a) (P b) (P c) = w₁ ∧
      q6 (P a) (P b) q / q6 (P a) (P b) (P c) = w₂ := by
    have e : w₂ = 1 - w₀ - w₁ := by linarith
    refine ⟨?_, ?_, ?_⟩ <;> (rw [div_eq_iff hd, hq, e]; dsimp [q6]; ring)
  intro x₁ hx₁ x₂ hx₂ heq
  obtain ⟨t₁, ht₁, hs₁⟩ := v5.mp hx₁; obtain ⟨t₂, ht₂, hs₂⟩ := v5.mp hx₂
  have hs₂' : x₂ ∈ y1 t₁ := if ht : t₁ = t₂ then ht ▸ hs₂ else by
    obtain ⟨nx, ny, c, h1, h2⟩ := hsep t₁ ht₁ t₂ ht₂ ht
    let L (v : V) := nx * (P v).1 + ny * (P v).2 - c
    have hlin {t x} (hx : x ∈ y1 t) : nx * (aff x).1 + ny * (aff x).2 - c = ∑ v ∈ t, x v * L v := by
      simp only [haff_t hx, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, L, mul_sum, mul_sub, sum_sub_distrib, ← sum_add_distrib, ← sum_mul, hx.2.2]
      exact congrArg₂ _ (sum_congr rfl fun _ _ => by ring) (one_mul c).symm
    have := (hlin hs₁).symm.trans (heq ▸ hlin hs₂)
    have := sum_nonneg (s := t₁) fun v m => mul_nonneg (hs₁.1 v) (sub_nonneg.mpr (h1 v m).1)
    exact f7 hs₂ fun v hv => by_contra fun hv1 => by
      linarith [add_sum_erase t₂ (fun u => x₂ u * L u) (hs₂.2.1 v hv),
        sum_nonpos (s := t₂.erase v) fun u m =>
          mul_nonpos_of_nonneg_of_nonpos (hs₂.1 u) (sub_nonpos.mpr (h2 u (mem_of_mem_erase m)).1),
        mul_neg_of_pos_of_neg (lt_of_le_of_ne (hs₂.1 v) hv.symm)
          (sub_neg.mpr ((h2 v (hs₂.2.1 v hv)).2 hv1))]
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp (hD3 t₁ ht₁)
  have hd := hdet _ ht₁ a (by simp) b (by simp) c (by simp) ab ac bc
  have := hcram hd (hs3 ab ac bc x₁ ▸ hs₁.2.2) ((haff_t hs₁).trans (hs3 ab ac bc _))
  have := hcram hd (hs3 ab ac bc x₂ ▸ hs₂'.2.2) (heq.trans ((haff_t hs₂').trans (hs3 ab ac bc _)))
  ext v; by_cases hv : v ∈ ({a, b, c} : Finset V)
  · rcases by simpa using hv with rfl | rfl | rfl <;> linarith
  · rw [v6 hs₁ hv, v6 hs₂' hv]
private lemma yx {V α : Type*} [AddCommMonoid α] [DecidableEq V] {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (f : V → α) :
    ∑ v ∈ ({a, b, c} : Finset V), f v = f a + f b + f c := by
  rw [sum_insert (by simp [ab, ac]), sum_pair bc, ← add_assoc]
private lemma e6 {V : Type*} [Fintype V] [DecidableEq V] {D : Finset (Finset V)}
    {P : V → ℝ × ℝ} {a b c : V} (ht : {a, b, c} ∈ D) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {w₀ w₁ w₂ : ℝ} (g0 : 0 ≤ w₀) (g1 : 0 ≤ w₁) (g2 : 0 ≤ w₂) (gs : w₀ + w₁ + w₂ = 1) :
    w₀ • P a + w₁ • P b + w₂ • P c ∈ (fun x : V → ℝ => ∑ v, x v • P v) '' z6 (q9 D) := by
  let x (v : V) := if v = a then w₀ else if v = b then w₁ else if v = c then w₂ else 0
  have hxt : x ∈ y1 {a, b, c} := ⟨fun _ => by dsimp only [x]; split_ifs <;> linarith, fun _ hv => by
      dsimp only [x] at hv; split_ifs at hv with h1 h2 h3
      exacts [by simp [h1], by simp [h2], by simp [h3], (hv rfl).elim],
    by simp [yx ab ac bc, x, ab.symm, ac.symm, bc.symm, gs]⟩
  refine ⟨x, v5.mpr ⟨_, ht, hxt⟩, ((sum_subset (subset_univ ({a, b, c} : Finset V))
      fun v _ hv => by simp [v6 hxt hv]).symm).trans
      (by simp [yx ab ac bc, x, ab.symm, ac.symm, bc.symm])⟩
private lemma i8 {V : Type*} [Fintype V] [DecidableEq V]
    (D : Finset (Finset V)) (hD3 : ∀ t ∈ D, t.card = 3) (P : V → ℝ × ℝ)
    (hdet : ∀ t ∈ D, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a ≠ b → a ≠ c → b ≠ c → q6 (P a) (P b) (P c) ≠ 0)
    (hmate : ∀ t ∈ D, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a ≠ b → a ≠ c → b ≠ c →
      (z5 (P a) = 1 ∧ z5 (P b) = 1 ∧ 0 ≤ (P a).1 * (P b).1 ∧ 0 ≤ (P a).2 * (P b).2) ∨
      (∃ t' ∈ D, ∃ d ∈ t', a ∈ t' ∧ b ∈ t' ∧ d ≠ a ∧ d ≠ b ∧
        q6 (P a) (P b) (P c) * q6 (P a) (P b) (P d) < 0))
    {q : ℝ × ℝ} (hq : q ∈ (fun x : V → ℝ => ∑ v, x v • P v) '' z6 (q9 D))
    (hqi : z5 q < 1) (hnv : ∀ v, q ≠ P v) :
    (fun x : V → ℝ => ∑ v, x v • P v) '' z6 (q9 D) ∈ nhds q := by
  let aff (x : V → ℝ) : ℝ × ℝ := ∑ v, x v • P v
  have haff_t {t x} (hx : x ∈ y1 t) : aff x = ∑ v ∈ t, x v • P v :=
    (sum_subset (subset_univ _) fun v _ hv => by simp [v6 hx hv]).symm
  have hcram {a b c : V} {w₀ w₁ w₂ : ℝ} {r : ℝ × ℝ} (hd : q6 (P a) (P b) (P c) ≠ 0)
      (hw : w₀ + w₁ + w₂ = 1) (hr : r = w₀ • P a + w₁ • P b + w₂ • P c) :
      q6 (P b) (P c) r / q6 (P a) (P b) (P c) = w₀ ∧ q6 (P c) (P a) r / q6 (P a) (P b) (P c) = w₁ ∧
      q6 (P a) (P b) r / q6 (P a) (P b) (P c) = w₂ := by
    have e : w₂ = 1 - w₀ - w₁ := by linarith
    refine ⟨?_, ?_, ?_⟩ <;> (
      rw [div_eq_iff hd, hr, e]
      simp only [q6, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  have htri {a b c} (hr : {a, b, c} ∈ D) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      {r} (g0 : 0 ≤ q6 (P b) (P c) r / q6 (P a) (P b) (P c))
      (g1 : 0 ≤ q6 (P c) (P a) r / q6 (P a) (P b) (P c))
      (g2 : 0 ≤ q6 (P a) (P b) r / q6 (P a) (P b) (P c)) : r ∈ aff '' z6 (q9 D) := by
    have hd := hdet _ hr a (by simp) b (by simp) c (by simp) ab ac bc
    refine (show _ = r from Prod.ext ?_ ?_) ▸ e6 hr ab ac bc g0 g1 g2
      (by rw [← add_div, ← add_div, div_eq_one_iff_eq hd]; dsimp only [q6]; ring) <;>
      (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        div_mul_eq_mul_div, ← add_div]; rw [div_eq_iff hd]; dsimp only [q6]; ring)
  obtain ⟨x, hx, rfl⟩ := hq; obtain ⟨t, ht, hxt⟩ := v5.mp hx
  have hdpos' {p r d} (h : 0 < q6 p r (aff x) / d) : {z | 0 < q6 p r z / d} ∈ nhds (aff x) :=
    (isOpen_lt continuous_const (((continuous_const.mul (continuous_snd.sub continuous_const)).sub
      (continuous_const.mul (continuous_fst.sub continuous_const))).div_const d)).mem_nhds h
  have hedge {u₁ u₂ u₃} (n12 : u₁ ≠ u₂) (n13 : u₁ ≠ u₃) (n23 : u₂ ≠ u₃) (he : t = {u₁, u₂, u₃})
      (p1 : 0 < x u₁) (p2 : 0 < x u₂) (z3 : x u₃ = 0) : aff '' z6 (q9 D) ∈ nhds (aff x) := by
    subst he; have hs : x u₁ + x u₂ + 0 = 1 := by simpa [yx n12 n13 n23, z3] using hxt.2.2
    have hqe : aff x = x u₁ • P u₁ + x u₂ • P u₂ + (0 : ℝ) • P u₃ := by
      simpa [yx n12 n13 n23, z3] using haff_t hxt
    obtain ⟨t', ht', u₄, h4, h1, h2, n41, n42, hneg⟩ :=
      (hmate _ ht u₁ (by simp) u₂ (by simp) u₃ (by simp) n12 n13 n23).resolve_left
      fun ⟨b1, b2, s1, s2⟩ => by
        have ha {r₁ r₂} (m : 0 ≤ r₁ * r₂) : |x u₁ * r₁ + x u₂ * r₂| = x u₁ * |r₁| + x u₂ * |r₂| :=
          (mul_nonneg_iff.mp m).elim (fun ⟨g1, g2⟩ => by simp [abs_of_nonneg, g1, g2,
              add_nonneg (mul_nonneg p1.le g1) (mul_nonneg p2.le g2)])
            fun ⟨g1, g2⟩ => by rw [abs_of_nonpos g1, abs_of_nonpos g2,
              abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos p1.le g1)
                (mul_nonpos_of_nonneg_of_nonpos p2.le g2))]; ring
        change z5 (aff x) < 1 at hqi
        simp only [z5, hqe, zero_smul, add_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, ha s1, ha s2] at hqi
        simp only [z5] at b1 b2
        linarith [show x u₁ * (|(P u₁).1| + |(P u₁).2|) = x u₁ by rw [b1, mul_one],
          show x u₂ * (|(P u₂).1| + |(P u₂).2|) = x u₂ by rw [b2, mul_one]]
    have ht'e : t' = {u₁, u₂, u₄} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, h1, h2, h4]) (by rw [hD3 t' ht',
        card_insert_of_notMem (by simp [n12, n41.symm]), card_pair n42.symm])).symm
    have hnb (u) (hd : q6 (P u₁) (P u₂) (P u) ≠ 0) :=
      let ⟨e1, e2, _⟩ := hcram hd hs (by simpa using hqe)
      Filter.inter_mem (hdpos' (e1.symm ▸ p1)) (hdpos' (e2.symm ▸ p2))
    filter_upwards [hnb u₃ fun e => by simp [e] at hneg, hnb u₄ fun e => by simp [e] at hneg]
      with z ⟨m11, m12⟩ ⟨m21, m22⟩
    exact if hsd : 0 ≤ q6 (P u₁) (P u₂) z / q6 (P u₁) (P u₂) (P u₃) then
      htri ht n12 n13 n23 m11.le m12.le hsd
    else htri (ht'e ▸ ht') n12 n41.symm n42.symm m21.le m22.le <| div_nonneg_iff.mpr <|
      (div_neg_iff.mp (not_le.mp hsd)).imp
        (fun ⟨g, d3⟩ => ⟨g.le, by nlinarith⟩) fun ⟨g, d3⟩ => ⟨g.le, by nlinarith⟩
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp (hD3 t ht)
  have hxs : x a + x b + x c = 1 := yx ab ac bc x ▸ hxt.2.2
  have hqe : (∑ v, x v • P v) = x a • P a + x b • P b + x c • P c :=
    (haff_t hxt).trans (yx ab ac bc _)
  rcases (hxt.1 a).lt_or_eq with ha | ha <;> rcases (hxt.1 b).lt_or_eq with hb | hb <;>
    rcases (hxt.1 c).lt_or_eq with hc | hc
  · obtain ⟨e0, e1, e2⟩ := hcram (hdet _ ht a (by simp) b (by simp) c (by simp) ab ac bc) hxs hqe
    filter_upwards [hdpos' (e0.symm ▸ ha), hdpos' (e1.symm ▸ hb), hdpos' (e2.symm ▸ hc)]
      with z g0 g1 g2 using htri ht ab ac bc g0.le g1.le g2.le
  · exact hedge ab ac bc rfl ha hb hc.symm
  · exact hedge ac ab bc.symm (by ext; simp only [mem_insert, mem_singleton, or_comm (b := _ = c)])
      ha hc hb.symm
  · exact (hnv a (hqe.trans (by rw [← hb, ← hc, show x a = 1 by linarith]; simp))).elim
  · exact hedge bc ab.symm ac.symm (by
      ext; simp only [mem_insert, mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩)
      hb hc ha.symm
  · exact (hnv b (hqe.trans (by rw [← ha, ← hc, show x b = 1 by linarith]; simp))).elim
  · exact (hnv c (hqe.trans (by rw [← ha, ← hb, show x c = 1 by linarith]; simp))).elim
  · linarith
private lemma i9 {V : Type*} [Fintype V] [DecidableEq V]
    (D : Finset (Finset V)) (hD_ne : D.Nonempty) (hD3 : ∀ t ∈ D, t.card = 3)
    (P : V → ℝ × ℝ) (hP_in : ∀ t ∈ D, ∀ v ∈ t, z5 (P v) ≤ 1)
    (hdet : ∀ t ∈ D, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a ≠ b → a ≠ c → b ≠ c → q6 (P a) (P b) (P c) ≠ 0)
    (hsep : ∀ t₁ ∈ D, ∀ t₂ ∈ D, t₁ ≠ t₂ → ∃ nx ny c : ℝ,
      (∀ v ∈ t₁, c ≤ nx * (P v).1 + ny * (P v).2 ∧ (v ∉ t₂ → c < nx * (P v).1 + ny * (P v).2)) ∧
      (∀ v ∈ t₂, nx * (P v).1 + ny * (P v).2 ≤ c ∧ (v ∉ t₁ → nx * (P v).1 + ny * (P v).2 < c)))
    (hmate : ∀ t ∈ D, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a ≠ b → a ≠ c → b ≠ c →
      (z5 (P a) = 1 ∧ z5 (P b) = 1 ∧ 0 ≤ (P a).1 * (P b).1 ∧ 0 ≤ (P a).2 * (P b).2) ∨
      (∃ t' ∈ D, ∃ d ∈ t', a ∈ t' ∧ b ∈ t' ∧ d ≠ a ∧ d ≠ b ∧
        q6 (P a) (P b) (P c) * q6 (P a) (P b) (P d) < 0)) :
    let aff (x : V → ℝ) : ℝ × ℝ := ∑ v, x v • P v
    Set.InjOn aff (z6 (q9 D)) ∧ (∀ q : ℝ × ℝ, z5 q ≤ 1 → ∃ x ∈ z6 (q9 D), aff x = q) := by
  intro aff; refine ⟨i7 D hD3 P hdet hsep, ?_⟩
  set img := aff '' z6 (q9 D)
  have hcl : IsClosed img := ((uz _).image
    (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const)).isClosed
  have hopen := fun {q} => i8 D hD3 P hdet hmate (q := q)
  have hmk := fun {a b c} => e6 (D := D) (P := P) (a := a) (b := b) (c := c)
  have hseg {p q} (hp : p ∈ img) (hpi : z5 p < 1) (hqi : z5 q < 1) (hpnv : ∀ v, p ≠ P v)
      (hnd : ∀ v, q6 p (P v) q ≠ 0) : q ∈ img := by
    let γ (s : ℝ) := (1 - s) • p + s • q
    have hγc : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    set S := {s ∈ Set.Icc (0 : ℝ) 1 | γ s ∈ img}; set s₀ := sSup S
    have hSb : BddAbove S := ⟨1, fun _ hs => hs.1.2⟩
    have hs₀ : s₀ ∈ S :=
      (isClosed_Icc.inter (hcl.preimage hγc)).csSup_mem ⟨0, by simp, by simpa [γ] using hp⟩ hSb
    have hγi : z5 (γ s₀) < 1 := (i6 _ _).trans_lt <| by
      rw [pj, pj, abs_of_nonneg (sub_nonneg.mpr hs₀.1.2), abs_of_nonneg hs₀.1.1]
      rcases hs₀.1.1.eq_or_lt with e | _; · simpa [← e] using hpi
      · nlinarith [sub_nonneg.mpr hs₀.1.2]
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp <| hγc.continuousAt.preimage_mem_nhds <|
      hopen hs₀.2 hγi fun v e => if h0 : s₀ = 0 then hpnv v (by simpa [γ, h0] using e)
        else hnd v ((mul_eq_zero.mp (by rw [← e]; dsimp [q6, γ]; ring : s₀ * _ = 0)).resolve_left
          h0)
    have hs1 : s₀ = 1 := by_contra fun ne => by
      have hlt : s₀ < min 1 (s₀ + δ / 2) := lt_min (lt_of_le_of_ne hs₀.1.2 ne) (by linarith)
      exact hlt.not_ge <| le_csSup hSb ⟨⟨by linarith [hs₀.1.1], min_le_left _ _⟩,
        hb (mem_ball.mpr (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
                             linarith [min_le_right 1 (s₀ + δ / 2)]))⟩
    simpa [γ, hs1] using hs₀.2
  obtain ⟨t₀, ht₀⟩ := hD_ne
  obtain ⟨a₀, b₀, c₀, ab₀, ac₀, bc₀, rfl⟩ := card_eq_three.mp (hD3 t₀ ht₀)
  have hd₀ := hdet _ ht₀ a₀ (by simp) b₀ (by simp) c₀ (by simp) ab₀ ac₀ bc₀
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 4)⁻¹
  have hε (n) : 0 < ε n ∧ ε n ≤ 1 / 4 := ⟨inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]),
    one_div (4 : ℝ) ▸ inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hεi : Function.Injective ε := fun _ _ h =>
    Nat.cast_injective (by linarith [inv_inj.mp h] : (_ : ℝ) = _)
  have havoid (z d : ℝ × ℝ) (hd : d ≠ 0) : ∀ᶠ n in Filter.atTop, ∀ v, z + ε n • d ≠ P v :=
    let ⟨N, hN⟩ := ((Set.finite_range P).preimage <| Function.Injective.injOn fun _ _ h =>
      hεi (smul_left_injective ℝ hd (add_left_cancel h))).bddAbove
    Filter.eventually_atTop.mpr ⟨N + 1, fun _ _ v hv => (hN ⟨v, hv.symm⟩).not_gt (by omega)⟩
  obtain ⟨n₀, hp₁_nv⟩ := (havoid ((1 / 3 : ℝ) • (P a₀ + P b₀ + P c₀)) (P a₀ - P b₀)
    (sub_ne_zero.mpr fun e => hd₀ (by simp [q6, e]))).exists
  set w₀ : ℝ := 1 / 3 + ε n₀; set w₁ : ℝ := 1 / 3 - ε n₀
  have hw₀ : 0 < w₀ := by dsimp [w₀]; linarith [(hε n₀).1]
  have hw₁ : 0 < w₁ := by dsimp [w₁]; linarith [(hε n₀).2]
  set p₁ := w₀ • P a₀ + w₁ • P b₀ + (1 / 3 : ℝ) • P c₀
  rw [show (1 / 3 : ℝ) • (P a₀ + P b₀ + P c₀) + ε n₀ • (P a₀ - P b₀) = p₁ by
    ext <;> simp [p₁, w₀, w₁] <;> ring] at hp₁_nv
  have hp₁_lt : z5 p₁ < 1 := by
    let sg (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1
    have hsg (r s) : sg r * s ≤ |s| ∧ sg r * r = |r| ∧ sg r ≠ 0 := by
      dsimp [sg]; split_ifs with g <;>
        simp [le_abs_self, neg_le_abs, abs_of_nonneg, abs_of_neg, g, not_le.mp]
    let L (q : ℝ × ℝ) := 1 - sg p₁.1 * q.1 - sg p₁.2 * q.2
    have hL (v) (hv : v ∈ ({a₀, b₀, c₀} : Finset V)) : 0 ≤ L (P v) := by
      have := hP_in _ ht₀ v hv; dsimp only [L, z5] at this ⊢
      linarith [(hsg p₁.1 (P v).1).1, (hsg p₁.2 (P v).2).1]
    have : 1 - z5 p₁ = w₀ * L (P a₀) + w₁ * L (P b₀) + 1 / 3 * L (P c₀) := by
      dsimp only [z5]; rw [← (hsg p₁.1 p₁.1).2.1, ← (hsg p₁.2 p₁.2).2.1]
      dsimp [L, p₁, w₀, w₁]; ring
    have := mul_nonneg hw₀.le (hL a₀ (by simp)); have := mul_nonneg hw₁.le (hL b₀ (by simp))
    have : 0 ≤ 1 / 3 * L (P c₀) := mul_nonneg (by norm_num) (hL c₀ (by simp))
    refine lt_of_le_of_ne (by linarith) fun _ => hd₀ ((mul_eq_zero.mp
      (show sg p₁.1 * q6 (P a₀) (P b₀) (P c₀) = 0 by
        have ea := (mul_eq_zero.mp (by linarith : w₀ * L (P a₀) = 0)).resolve_left hw₀.ne'
        have eb := (mul_eq_zero.mp (by linarith : w₁ * L (P b₀) = 0)).resolve_left hw₁.ne'
        have ec : L (P c₀) = 0 := by linarith
        dsimp only [q6, L] at ea eb ec ⊢
        linear_combination ((P c₀).2 - (P a₀).2) * (ea - eb) -
          ((P b₀).2 - (P a₀).2) * (ea - ec))).resolve_left (hsg p₁.1 0).2.2)
  have hnv_in {r} (hr : z5 r < 1) (hrnv : ∀ v, r ≠ P v) : r ∈ img := by
    obtain ⟨x₀, hx₀, hxp, hxr⟩ : ∃ x₀ : ℝ, |x₀| ≤ 1 / 8 ∧ x₀ ≠ p₁.1 ∧ x₀ ≠ r.1 :=
      if c0 : 0 ≠ p₁.1 ∧ 0 ≠ r.1 then ⟨0, by norm_num, c0⟩
      else if c1 : 1 / 8 ≠ p₁.1 ∧ 1 / 8 ≠ r.1 then ⟨1 / 8, by norm_num, c1⟩
      else ⟨-1 / 8, by norm_num, by simp only [not_and_or, not_ne_iff] at c0 c1; constructor <;>
        (rcases c0 with _ | _ <;> rcases c1 with _ | _ <;> linarith)⟩
    let bad (e : ℝ × ℝ) := Set.range fun v => e.2 + (x₀ - e.1) * ((P v).2 - e.2) / ((P v).1 - e.1)
    obtain ⟨N, hN⟩ := (((Set.finite_range _).union (Set.finite_range _)).preimage
      hεi.injOn : (ε ⁻¹' (bad p₁ ∪ bad r)).Finite).bddAbove
    let y₀ := ε (N + 1)
    have hnd {e} (hx : x₀ ≠ e.1) (hnv : ∀ v, e ≠ P v) (hm : y₀ ∉ bad e) (v)
        (h0 : q6 e (P v) (x₀, y₀) = 0) : False := by
      dsimp only [q6] at h0; rcases eq_or_ne ((P v).1 - e.1) 0 with h1 | h1
      · rw [h1] at h0; exact hnv v (Prod.ext (by linarith) (by linarith [(mul_eq_zero.mp
          (by linarith : ((P v).2 - e.2) * (x₀ - e.1) = 0)).resolve_right (sub_ne_zero.mpr hx)]))
      · exact hm ⟨v, by dsimp only; rw [add_div' _ _ _ h1, div_eq_iff h1]; linarith⟩
    have hmi : z5 (x₀, y₀) < 1 := by
      dsimp [z5, y₀]; rw [abs_of_pos (hε _).1]; linarith [(hε (N + 1)).2]
    have hmr := hnd hxr hrnv fun m => Nat.not_succ_le_self N (hN (.inr m))
    exact hseg (hseg (hmk ht₀ ab₀ ac₀ bc₀ hw₀.le hw₁.le (by norm_num) (by dsimp [w₀, w₁]; ring))
      hp₁_lt hmi hp₁_nv (hnd hxp hp₁_nv fun m => Nat.not_succ_le_self N (hN (.inl m)))) hmi hr
      (fun v e => hmr v (by rw [← e]; dsimp [q6]; ring))
      fun v h0 => hmr v (by dsimp [q6] at h0 ⊢; linarith)
  have ht0 : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  intro q hq; set d : ℝ × ℝ := if q = 0 then (1, 0) else -q
  refine hcl.mem_of_tendsto (by simpa using tendsto_const_nhds.add (ht0.smul_const d) :
      Filter.Tendsto (fun n => q + ε n • d) _ _)
    ((havoid q d (by by_cases h : q = 0 <;> simp [d, h])).mono fun n hv => hnv_in ?_ hv)
  by_cases h : q = 0
  · simp [d, h, z5, abs_of_pos (hε n).1]; linarith [(hε n).2]
  · rw [show q + ε n • d = (1 - ε n) • q by rw [sub_smul, one_smul, sub_eq_add_neg]; simp [d, h],
      pj, abs_of_pos (by linarith [(hε n).2])]
    nlinarith [hε n, show 0 ≤ z5 q from add_nonneg (abs_nonneg q.1) (abs_nonneg q.2)]
private noncomputable def w1 (u : ai 3) : ℝ := |u 1| + ‖(⟨u 0, u 2⟩ : ℂ)‖
private noncomputable def k2 (x y : ℝ) : ℝ := Real.sqrt (max 0 ((1 - |y|) ^ 2 - x ^ 2))
private lemma g8 {u : ai 3} :
    (w1 u ≤ 1 ↔ z5 (u 0, u 1) ≤ 1 ∧ |u 2| ≤ k2 (u 0) (u 1)) ∧
    (w1 u = 1 ↔ z5 (u 0, u 1) ≤ 1 ∧ |u 2| = k2 (u 0) (u 1)) := by
  have hsq : ‖(⟨u 0, u 2⟩ : ℂ)‖ ^ 2 = u 0 ^ 2 + u 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hr (hl : z5 (u 0, u 1) ≤ 1) : k2 (u 0) (u 1) ^ 2 = (1 - |u 1|) ^ 2 - u 0 ^ 2 :=
    (Real.sq_sqrt (le_max_left _ _)).trans
      (max_eq_right (by dsimp [z5] at hl; nlinarith [abs_nonneg (u 0), sq_abs (u 0)]))
  have hnn : 0 ≤ k2 (u 0) (u 1) := Real.sqrt_nonneg _
  have hl_of (h : w1 u ≤ 1) : z5 (u 0, u 1) ≤ 1 := by
    dsimp [w1, z5] at h ⊢; linarith [Complex.abs_re_le_norm (⟨u 0, u 2⟩ : ℂ)]
  have := norm_nonneg (⟨u 0, u 2⟩ : ℂ); have := abs_nonneg (u 0)
  have := abs_nonneg (u 2); have := sq_abs (u 2)
  dsimp only [w1, z5] at hl_of hr ⊢
  exact ⟨⟨fun h => ⟨hl_of h, by nlinarith [hr (hl_of h)]⟩, fun ⟨hl, _⟩ => by nlinarith [hr hl]⟩,
    ⟨fun h => ⟨hl_of h.le, by nlinarith [hr (hl_of h.le)]⟩, fun ⟨hl, _⟩ => by nlinarith [hr hl]⟩⟩
private lemma jy (p : ℝ × ℝ) : w1 (w6 p.1 p.2 0) = z5 p := by
  change |p.2| + ‖(p.1 : ℂ)‖ = |p.1| + |p.2|; rw [Complex.norm_real, Real.norm_eq_abs, add_comm]
private lemma b5 {p : ℝ × ℝ} (hp : z5 p ≤ 1) :
    k2 p.1 p.2 = 0 ↔ z5 p = 1 := by
  have h : z5 p ≤ 1 ∧ |(0 : ℝ)| = k2 p.1 p.2 ↔ _ := (@g8 (w6 p.1 p.2 0)).2.symm
  rwa [jy, and_iff_right hp, abs_zero, eq_comm] at h
private lemma ja : let H : Set (ai 3) := {u | w1 u ≤ 1 ∧ u 2 ≤ 0}
    ∃ (gH : H ≃ₜ aq 3) (gB : {w : ai 3 | w1 w ≤ 1} ≃ₜ aq 3) (foldH : ai 3 → ai 3),
      (∀ u : H, ‖(gH u : ai 3)‖ = 1 ↔ u.1 2 = 0 ∨ w1 u.1 = 1) ∧
      (∀ w, ‖(gB w : ai 3)‖ = w1 w.1) ∧ Continuous foldH ∧ (∀ u, w1 (foldH u) = w1 u) ∧
      (∀ w, w1 w ≤ 1 → ∃ u ∈ H, foldH u = w) ∧ (∀ u₁ ∈ H, ∀ u₂ ∈ H, foldH u₁ = foldH u₂ ↔
        u₁ = u₂ ∨ (u₁ 2 = 0 ∧ u₂ 2 = 0 ∧ u₁ 1 = u₂ 1 ∧ u₁ 0 = -u₂ 0)) := by
  intro H
  have cp (i : Fin 3) : Continuous fun u : ai 3 => u i := (EuclideanSpace.proj i).continuous
  have cC (i j : Fin 3) : Continuous fun u : ai 3 => (⟨u i, u j⟩ : ℂ) :=
    ((Complex.continuous_ofReal.comp (cp i)).add ((Complex.continuous_ofReal.comp (cp j)).mul
      (continuous_const (y := Complex.I)))).congr fun _ => Complex.ext (by simp) (by simp)
  obtain ⟨gB, hgB⟩ := sw (by omega) w1 ((cp 1).abs.add (continuous_norm.comp (cC 0 2)))
    (fun t w ht => by
      simp only [w1, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, mul_add]
      rw [show (⟨t * w 0, t * w 2⟩ : ℂ) = t • ⟨w 0, w 2⟩ from Complex.ext (by simp) (by simp),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht])
    (fun w hw => by_contra fun h => hw <| by
      have hn : |w 1| + ‖(⟨w 0, w 2⟩ : ℂ)‖ ≤ 0 := not_lt.mp h
      have h0 := norm_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (w 1)]) (norm_nonneg _))
      ext ⟨i, hi⟩; rcases i with _ | _ | _ | i <;> dsimp <;>
        first | exact congrArg Complex.re h0 | exact congrArg Complex.im h0 | omega |
          exact abs_eq_zero.mp (by linarith [norm_nonneg (⟨w 0, w 2⟩ : ℂ), abs_nonneg (w 1)]))
  have cr : Continuous fun u : ai 3 => k2 (u 0) (u 1) :=
    (continuous_const.max (((continuous_const.sub
      (EuclideanSpace.proj (1 : Fin 3)).continuous.abs).pow 2).sub
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2))).sqrt
  have hsi (w : {w : ai 3 | w1 w ≤ 1}) :
      w6 (w.1 0) (w.1 1) ((w.1 2 - k2 (w.1 0) (w.1 1)) / 2) ∈ H := by
    obtain ⟨hl, hz⟩ := g8.1.mp w.2; rw [abs_le] at hz
    exact ⟨g8.1.mpr ⟨hl, abs_le.mpr (by dsimp [w6]; constructor <;> linarith)⟩,
      by dsimp [w6]; linarith⟩
  let shift : H ≃ₜ {w : ai 3 | w1 w ≤ 1} :=
    ⟨⟨fun u => ⟨w6 (u.1 0) (u.1 1) (2 * u.1 2 + k2 (u.1 0) (u.1 1)), g8.1.mpr <| by
        obtain ⟨hl, hz⟩ := g8.1.mp u.2.1; rw [abs_of_nonpos u.2.2] at hz
        exact ⟨hl, abs_le.mpr (by dsimp [w6]; constructor <;> linarith [u.2.2])⟩⟩,
      fun w => ⟨_, hsi w⟩, fun _ => xQ (y6 rfl rfl (by dsimp; ring)),
      fun _ => xQ (y6 rfl rfl (by dsimp; ring))⟩,
     ((vj (cp 0) (cp 1) ((continuous_const.mul (cp 2)).add cr)).comp
       continuous_subtype_val).subtype_mk _,
     ((vj (cp 0) (cp 1) (((cp 2).sub cr).div_const 2)).comp continuous_subtype_val).subtype_mk hsi⟩
  let sqC (ζ : ℂ) : ℂ := ζ ^ 2 / (‖ζ‖ : ℂ)
  have hsn (ζ : ℂ) : ‖sqC ζ‖ = ‖ζ‖ := if h : ζ = 0 then by simp [sqC, h] else by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ζ),
      sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]
  have hc := ((continuous_iff_continuousAt (f := sqC)).mpr fun ζ => if h : ζ = 0 then
      continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun w hw => by
        rw [dist_eq_norm, show sqC ζ = 0 by simp [sqC, h], sub_zero, hsn]; simpa [h] using hw⟩
    else (continuousAt_id.pow 2).div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (by simp [h])).comp (cC 2 0)
  let foldH (u : ai 3) : ai 3 := w6 (sqC ⟨u 2, u 0⟩).re (u 1) (sqC ⟨u 2, u 0⟩).im
  have hfn (u : ai 3) : w1 (foldH u) = w1 u := by
    change |u 1| + ‖sqC ⟨u 2, u 0⟩‖ = _; rw [hsn]
    simp [w1, Complex.norm_def, Complex.normSq_apply, add_comm]
  refine ⟨shift.trans gB, gB, foldH, fun u => ?_, hgB,
    vj (Complex.continuous_re.comp hc) (cp 1) (Complex.continuous_im.comp hc),
    hfn, fun w _ => ?_, fun u₁ h₁ u₂ h₂ => ?_⟩
  · have hl := (g8.1.mp u.2.1).1; set r := k2 (u.1 0) (u.1 1)
    simp only [Homeomorph.trans_apply, hgB, g8.2, abs_of_nonpos u.2.2]
    change z5 (u.1 0, u.1 1) ≤ 1 ∧ |2 * u.1 2 + r| = r ↔ _
    simp only [hl, true_and, abs_eq (show 0 ≤ r from Real.sqrt_nonneg _)]
    constructor <;> rintro (_ | _) <;> [left; right; left; right] <;> linarith
  · set ξ : ℂ := ⟨w 0, w 2⟩
    let ζ : ℂ := -(‖ξ‖ : ℂ) * Complex.exp ((Complex.arg ξ / 2 : ℝ) * Complex.I)
    have hζr : ζ.re ≤ 0 := by
      simp only [ζ, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, neg_nonpos]
      exact mul_nonneg (norm_nonneg ξ) (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Complex.neg_pi_lt_arg ξ], by linarith [Complex.arg_le_pi ξ]⟩)
    have hsq : sqC ζ = ξ := if h0 : ξ = 0 then by simp [sqC, ζ, h0] else by
      set θ : ℂ := (Complex.arg ξ / 2 : ℝ) * Complex.I
      dsimp only [sqC]; rw [show ‖ζ‖ = ‖ξ‖ by
          dsimp only [ζ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp,
        show ζ ^ 2 = (‖ξ‖ : ℂ) * ((‖ξ‖ : ℂ) * Complex.exp (Complex.arg ξ * Complex.I)) by
          rw [show (Complex.arg ξ : ℂ) * Complex.I = θ + θ by dsimp [θ]; push_cast; ring,
            Complex.exp_add]; dsimp [ζ]; ring, Complex.norm_mul_exp_arg_mul_I,
        mul_div_cancel_left₀ _ (by simp [h0])]
    have hfu : foldH (w6 ζ.im (w 1) ζ.re) = w := by
      apply y6 <;> simp [foldH, hsq, ξ]
    exact ⟨_, ⟨by rwa [← hfn, hfu], hζr⟩, hfu⟩
  · set ζ₁ : ℂ := ⟨u₁ 2, u₁ 0⟩; set ζ₂ : ℂ := ⟨u₂ 2, u₂ 0⟩
    rw [show foldH u₁ = foldH u₂ ↔ sqC ζ₁ = sqC ζ₂ ∧ u₁ 1 = u₂ 1 from
      ⟨fun h => ⟨Complex.ext (congrArg (· 0) h) (congrArg (· 2) h), congrArg (· 1) h⟩,
       fun ⟨e, ey⟩ => by
         apply y6 <;> simp [foldH, ζ₁, ζ₂, e, ey]⟩]
    refine ⟨fun ⟨he, ey⟩ => ?_, by
      rintro (rfl | ⟨z1, z2, ey, ex⟩); · exact ⟨rfl, rfl⟩
      rw [show ζ₁ = -ζ₂ from Complex.ext (by simp [ζ₁, ζ₂, z1, z2]) (by simp [ζ₁, ζ₂, ex])]
      simp [sqC, ey]⟩
    have hn : ‖ζ₁‖ = ‖ζ₂‖ := by rw [← hsn ζ₁, ← hsn ζ₂, he]
    have h2 : ζ₁ ^ 2 = ζ₂ ^ 2 := if h : ‖ζ₂‖ = 0 then by
        simp [norm_eq_zero.mp h, norm_eq_zero.mp (hn.trans h)]
      else (div_left_inj' (Complex.ofReal_ne_zero.mpr h)).mp (by dsimp [sqC] at he; rwa [hn] at he)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with e | e
    · exact .inl (by ext ⟨i, hi⟩; rcases i with _ | _ | _ | i <;>
        first | exact congrArg Complex.im e | exact ey | exact congrArg Complex.re e | omega)
    · have er : u₁ 2 = -u₂ 2 := congrArg Complex.re e
      exact .inr ⟨by linarith [h₁.2, h₂.2], by linarith [h₁.2, h₂.2], ey, congrArg Complex.im e⟩
private lemma jb {V W : Type*} [Finite V] [DecidableEq V]
    [DecidableEq W] {K' : FinSimplicialComplex V} {K : FinSimplicialComplex W}
    {q : V → W} {a b r₁ r₂ : V} (hglue : IsTypeIIGluing K' K q a b r₁ r₂)
    {F : Finset (Finset V)} (hball' : v7 K'.faces F)
    (hT₁F : ({a, b, r₁} : Finset V) ∈ F) (hT₂F : ({a, b, r₂} : Finset V) ∈ F)
    (P : V → ℝ × ℝ) (hPa : P a = (0, -1)) (hPb : P b = (0, 1))
    (hPr₁ : P r₁ = (-1, 0)) (hPr₂ : P r₂ = (1, 0))
    (hD_ne : ((F.erase {a, b, r₁}).erase {a, b, r₂}).Nonempty)
    (hD3 : ∀ t ∈ (F.erase {a, b, r₁}).erase {a, b, r₂}, t.card = 3)
    (hP_in : ∀ t ∈ (F.erase {a, b, r₁}).erase {a, b, r₂}, ∀ v ∈ t, |(P v).1| + |(P v).2| ≤ 1)
    (hdet : ∀ t ∈ (F.erase {a, b, r₁}).erase {a, b, r₂}, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t,
      u ≠ v → u ≠ w → v ≠ w → q6 (P u) (P v) (P w) ≠ 0)
    (hsep : ∀ t₁ ∈ (F.erase {a, b, r₁}).erase {a, b, r₂},
      ∀ t₂ ∈ (F.erase {a, b, r₁}).erase {a, b, r₂}, t₁ ≠ t₂ → ∃ nx ny c : ℝ,
      (∀ v ∈ t₁, c ≤ nx * (P v).1 + ny * (P v).2 ∧ (v ∉ t₂ → c < nx * (P v).1 + ny * (P v).2)) ∧
      (∀ v ∈ t₂, nx * (P v).1 + ny * (P v).2 ≤ c ∧ (v ∉ t₁ → nx * (P v).1 + ny * (P v).2 < c)))
    (hmate : ∀ t ∈ (F.erase {a, b, r₁}).erase {a, b, r₂}, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t,
      u ≠ v → u ≠ w → v ≠ w → (|(P u).1| + |(P u).2| = 1 ∧ |(P v).1| + |(P v).2| = 1 ∧
        0 ≤ (P u).1 * (P v).1 ∧ 0 ≤ (P u).2 * (P v).2) ∨
      (∃ t' ∈ (F.erase {a, b, r₁}).erase {a, b, r₂}, ∃ d ∈ t', u ∈ t' ∧ v ∈ t' ∧ d ≠ u ∧ d ≠ v ∧
        q6 (P u) (P v) (P w) * q6 (P u) (P v) (P d) < 0))
    (hno_ab : ∀ t ∈ (F.erase {a, b, r₁}).erase {a, b, r₂}, ¬ ({a, b} : Finset V) ⊆ t)
    (hP_bd : ∀ t ∈ (F.erase {a, b, r₁}).erase {a, b, r₂}, ∀ v ∈ t,
      |(P v).1| + |(P v).2| = 1 → v ∈ ({a, b, r₁, r₂} : Finset V)) :
    v7 K.faces (((F.erase {a, b, r₁}).erase {a, b, r₂}).image fun t => t.image q) := by
  classical
  cases nonempty_fintype V
  obtain ⟨hD_inj, hD_surj⟩ := i9 _ hD_ne hD3 P hP_in hdet hsep hmate
  clear hD_ne hdet hsep hmate
  generalize hD_def : (F.erase {a, b, r₁}).erase {a, b, r₂} = D at *
  rcases hglue with ⟨hab, har₁, har₂, hbr₁, hbr₂, hr₁₂, _, _, hnr₁₂, hcommon, hqr, hqinj, hKf⟩
  rcases fz.mp hball' with ⟨hfs', hFK', φ, hφbd⟩
  obtain ⟨gH, gB, foldH, hgH, hgB, hfold_c, hfold_μ, hfold_surj, hfold_fib⟩ := ja
  let RD := z6 (q9 D); let RF := z6 (q9 F)
  set Q4 : Finset V := {a, b, r₁, r₂}
  set TU : Set (V → ℝ) := y1 {a, b, r₁} ∪ y1 {a, b, r₂}
  let aff (x : V → ℝ) : ℝ × ℝ := ∑ v, x v • P v
  let bz (x : V → ℝ) : ℝ := if x ∈ TU then 0 else -k2 (aff x).1 (aff x).2
  let bmap (x : V → ℝ) : ai 3 := w6 (aff x).1 (aff x).2 (bz x)
  have hDF : D ⊆ F := hD_def ▸ (erase_subset _ _).trans (erase_subset _ _)
  have hFK {t} (ht : t ∈ F) (hne : t.Nonempty) : t ∈ K'.faces :=
    hFK' (mem_biUnion.mpr ⟨t, ht, mem_erase.mpr ⟨hne.ne_empty, by simp⟩⟩)
  have hDK' {t} (ht : t ∈ D) : t ∈ K'.faces := hFK (hDF ht) (card_pos.mp (by rw [hD3 _ ht]; omega))
  have hFeq {x} : x ∈ RF ↔ x ∈ TU ∨ x ∈ RD := by
    dsimp only [RF, RD]; subst hD_def
    simp only [v5, TU, Set.mem_union, mem_erase]
    exact ⟨fun ⟨t, ht, m⟩ => if c1 : t = {a, b, r₁} then .inl (.inl (c1 ▸ m))
        else if c2 : t = {a, b, r₂} then .inl (.inr (c2 ▸ m))
        else .inr ⟨t, ⟨c2, c1, ht⟩, m⟩,
      fun o => o.elim (·.elim (⟨_, hT₁F, ·⟩) (⟨_, hT₂F, ·⟩)) fun ⟨t, ⟨_, _, ht⟩, m⟩ => ⟨t, ht, m⟩⟩
  clear hD_def hDF
  have hno12 {s x} (hs : s ∈ K'.faces) (hx : x ∈ y1 s) : x r₁ = 0 ∨ x r₂ = 0 :=
    by_contra fun h => hnr₁₂ <| hfs'.2 _ hs _
      (by simp [insert_subset_iff, hx.2.1 r₁ (h ∘ .inl), hx.2.1 r₂ (h ∘ .inr)]) (by simp)
  have hspTU {s x} (hx : x ∈ y1 s) (hsp : ∀ v, x v ≠ 0 → v ∈ Q4)
      (hz : x r₁ = 0 ∨ x r₂ = 0) : x ∈ TU := by
    have h1 {u w} (z : x u = 0) (hQ : ∀ v ∈ Q4, v ≠ u → v ∈ ({a, b, w} : Finset V)) :=
      f7 hx fun v hv => hQ v (hsp v hv) fun e => hv (e ▸ z)
    exact hz.elim (fun z => .inr (h1 z (by simp [Q4]))) fun z => .inl (h1 z (by simp [Q4]))
  have hsum4 {α : Type} [AddCommMonoid α] (f : V → α) : ∑ v ∈ Q4, f v = f a + f b + f r₁ + f r₂ :=
    by rw [sum_insert (by simp [hab, har₁, har₂]), sum_insert (by simp [hbr₁, hbr₂]),
         sum_pair hr₁₂]; simp [add_assoc]
  have haff4 {x} (hx : x ∈ y1 Q4) : aff x = (x r₂ - x r₁, x b - x a) := by
    rw [show aff x = _ from (sum_subset (subset_univ Q4) fun v _ hv =>
      by simp [v6 hx hv]).symm, hsum4]; ext <;> simp [hPa, hPb, hPr₁, hPr₂] <;> ring
  let unT (p : ℝ × ℝ) (v : V) : ℝ := if v = r₁ then max (-p.1) 0 else if v = r₂ then max p.1 0
    else if v = a then (1 - |p.1| - p.2) / 2 else if v = b then (1 - |p.1| + p.2) / 2 else 0
  have hTU {x} (hx : x ∈ TU) : aff x = (x r₂ - x r₁, x b - x a) ∧ unT (aff x) = x ∧
      z5 (aff x) ≤ 1 ∧ (x a = 0 ∨ x b = 0 → z5 (aff x) = 1) := by
    have ⟨hq, hz⟩ : x ∈ y1 Q4 ∧ (x r₁ = 0 ∨ x r₂ = 0) := hx.elim (fun g => ⟨f7 g fun _ m => by
        rcases by simpa using g.2.1 _ m with rfl | rfl | rfl <;> simp [Q4],
        hno12 (hFK hT₁F (by simp)) g⟩)
      fun g => ⟨f7 g fun _ m => by
        rcases by simpa using g.2.1 _ m with rfl | rfl | rfl <;> simp [Q4],
        hno12 (hFK hT₂F (by simp)) g⟩
    have hsm := hsum4 x ▸ hq.2.2; have hae := haff4 hq
    have hax : |x r₂ - x r₁| = x r₁ + x r₂ := by
      rcases hz with z | z <;> simp [z, abs_of_nonneg (hq.1 _)]
    refine ⟨hae, funext fun v => by
      dsimp only [unT]; rw [hae]; split_ifs with c1 c2 c3 c4
      · subst v; rcases hz with z | z <;> simp [z, hq.1 r₁, hq.1 r₂]
      · subst v; rcases hz with z | z <;> simp [z, hq.1 r₁, hq.1 r₂]
      · subst v; linarith
      · subst v; linarith
      · exact (v6 hq (by simp [Q4, c1, c2, c3, c4])).symm, by
         dsimp [z5]; rw [hae, hax]
         linarith [(abs_le.mpr ⟨by linarith [hq.1 b], by linarith [hq.1 a]⟩ :
           |x b - x a| ≤ x a + x b)],
      fun h => by dsimp [z5]; rw [hae, hax]
                  rcases h with e | e <;> simp [e, abs_of_nonneg (hq.1 _)] <;> linarith⟩
  have hT_inj : Set.InjOn aff TU :=
    fun _ h1 _ h2 e => (hTU h1).2.1.symm.trans ((congrArg unT e).trans (hTU h2).2.1)
  have hunT {p : ℝ × ℝ} (hp : z5 p ≤ 1) : unT p ∈ TU ∧ aff (unT p) = p := by
    have ⟨pm1, pm2⟩ : max (-p.1) 0 + max p.1 0 = |p.1| ∧ max p.1 0 - max (-p.1) 0 = p.1 := by
      rcases le_total p.1 0 with g | g <;> simp [g, abs_of_nonpos, abs_of_nonneg]
    have hx : unT p ∈ y1 Q4 := ⟨fun _ => by
         dsimp [z5] at hp; dsimp [unT]; split_ifs <;>
         linarith [le_max_right (-p.1) 0, le_max_right p.1 0, neg_le_abs p.2, le_abs_self p.2],
       fun _ hv => by_contra fun h => hv (by simp [Q4, not_or] at h; simp [unT, h]),
       by simp only [hsum4, unT, ↓reduceIte, har₁, har₂, hbr₁, hbr₂, hab.symm, hr₁₂.symm]; linarith⟩
    exact ⟨hspTU hx hx.2.1 ((le_total 0 p.1).imp (fun g => by simp [unT, g])
        fun g => by simp [unT, hr₁₂.symm, g]), by
      rw [haff4 hx]; simp only [unT, ↓reduceIte, har₁, har₂, hbr₁, hbr₂, hab.symm, hr₁₂.symm]
      exact Prod.ext pm2 (by ring)⟩
  have hTD {x} (hT : x ∈ TU) (hD : x ∈ RD) : z5 (aff x) = 1 :=
    let ⟨t, ht, m⟩ := v5.mp hD
    (hTU hT).2.2.2 <| by_contra fun h =>
      hno_ab t ht (by simp [insert_subset_iff, m.2.1 a (h ∘ .inl), m.2.1 b (h ∘ .inr)])
  have hD_in {x} (hx : x ∈ RD) : z5 (aff x) ≤ 1 := let ⟨t, ht, m⟩ := v5.mp hx; (e5 P m).trans
      ((sum_le_sum fun v hv => mul_le_of_le_one_right (m.1 v) (hP_in t ht v hv)).trans_eq m.2.2)
  have hD_bd {y} (hy : y ∈ RD) (h1 : z5 (aff y) = 1) : y ∈ TU := by
    obtain ⟨t, ht, m⟩ := v5.mp hy
    refine hspTU m (fun v hv => hP_bd t ht v (m.2.1 v hv)
      (le_antisymm (hP_in t ht v (m.2.1 v hv)) (by_contra fun hlt => ?_))) (hno12 (hDK' ht) m)
    linarith [(e5 P m).trans_lt (sum_lt_sum
      (fun u hu => mul_le_of_le_one_right (m.1 u) (hP_in t ht u hu))
      ⟨v, m.2.1 v hv, mul_lt_of_lt_one_right (lt_of_le_of_ne (m.1 v) hv.symm) (not_le.mp hlt)⟩),
      m.2.2]
  have haff_c : Continuous aff :=
    continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const
  have hbz_c : ContinuousOn bz RF := (r6 ((zz _).union (zz _))
      (nw _) (continuousOn_const.congr fun _ m => if_pos m)
      ((continuous_const.max (((continuous_const.sub haff_c.snd.abs).pow 2).sub
        (haff_c.fst.pow 2))).sqrt.neg
        |>.continuousOn.congr fun x hx => by
          dsimp [bz]; split_ifs with hT
          · exact (neg_eq_zero.mpr ((b5 (hTD hT hx).le).mpr (hTD hT hx))).symm
          · rfl)).mono fun _ => hFeq.mp
  have hnotT {y} (hy : y ∈ RF) (c : y ∉ TU) (e : -k2 (aff y).1 (aff y).2 = 0) : False :=
    let hd := (hFeq.mp hy).resolve_left c
    c (hD_bd hd ((b5 (hD_in hd)).mp (neg_eq_zero.mp e)))
  have hbmap {x} (hx : x ∈ RF) :
      (w1 (bmap x) ≤ 1 ∧ bmap x 2 ≤ 0) ∧ (bmap x 2 = 0 ∨ w1 (bmap x) = 1) :=
    if hT : x ∈ TU then have z : bmap x 2 = 0 := if_pos hT
      ⟨⟨by simpa [bmap, bz, hT, jy] using (hTU hT).2.2.1, z.le⟩, .inl z⟩
    else have hc := g8.2.mpr ⟨hD_in ((hFeq.mp hx).resolve_left hT), by simp [bmap, bz, hT, w6, k2]⟩
      ⟨⟨hc.le, by simp [bmap, bz, hT, w6, k2]⟩, .inr hc⟩
  set B : Set (z6 K'.faces) := {x | x.1 ∈ RF}
  have : CompactSpace (z6 K'.faces) := isCompact_iff_compactSpace.mp (uz _)
  let ψ (x : B) : ao 3 := ⟨(gH ⟨bmap x.1.1, (hbmap x.2).1⟩).1,
    mem_sphere_zero_iff_norm.mpr ((hgH _).mpr (hbmap x.2).2)⟩
  have hψ_bij : Function.Bijective ψ := ⟨fun x₁ x₂ h => xQ <| xQ <| by
      have hb := congrArg Subtype.val
        (gH.injective (xQ (congrArg (Subtype.val : ao 3 → ai 3) h)))
      have ha : aff x₁.1.1 = aff x₂.1.1 := Prod.ext (congrArg (· 0) hb) (congrArg (· 1) hb)
      have h2 := congrArg (· 2) hb
      by_cases c1 : x₁.1.1 ∈ TU <;> by_cases c2 : x₂.1.1 ∈ TU <;>
        simp only [bmap, w6, bz, c1, c2, ↓reduceIte] at h2
      · exact hT_inj c1 c2 ha
      · exact (hnotT x₂.2 c2 (show -_ = 0 from h2.symm)).elim
      · exact (hnotT x₁.2 c1 (show -_ = 0 from h2)).elim
      · exact hD_inj ((hFeq.mp x₁.2).resolve_left c1) ((hFeq.mp x₂.2).resolve_left c2) ha,
    fun q₀ => by
      set u := gH.symm ⟨q₀.1, sphere_subset_closedBall q₀.2⟩
      have hl := (g8.1.mp u.2.1).1
      have hmk (x) (hx : x ∈ RF) (ha : aff x = (u.1 0, u.1 1)) (hz : bz x = u.1 2) :
          ∃ z, ψ z = q₀ := ⟨⟨⟨x, ww hFK' hx⟩, hx⟩, xQ <|
        (congrArg (fun z => (gH z).1) (xQ (show bmap x = u.1 by
          apply y6 <;> simp [bmap, ha, hz]))).trans
          (congrArg Subtype.val (gH.apply_symm_apply _))⟩
      rcases (hgH u).mp (by simp [u, zj q₀]) with hz | hc
      · exact hmk _ (hFeq.mpr (.inl (hunT hl).1)) (hunT hl).2 ((if_pos (hunT hl).1).trans hz.symm)
      · have hz := (abs_of_nonpos u.2.2).symm.trans (g8.2.mp hc).2
        obtain ⟨x, hxD, hax⟩ := hD_surj _ hl; change aff x = _ at hax
        refine hmk x (hFeq.mpr (.inr hxD)) hax ?_
        dsimp [bz]; split_ifs with hT
        · have := (b5 (hTD hT hxD).le).mpr (hTD hT hxD); rw [hax] at this; linarith
        · rw [hax]; linarith⟩
  have hbv : Continuous fun x : B => x.1.1 := continuous_subtype_val.comp continuous_subtype_val
  set ψH := xq ((nw _).preimage continuous_subtype_val).isCompact ψ
    ((continuous_subtype_val.comp (gH.continuous.comp ((vj (haff_c.comp hbv).fst
      (haff_c.comp hbv).snd (hbz_c.comp_continuous hbv fun x => x.2)).subtype_mk _))).subtype_mk _)
    hψ_bij
  obtain ⟨Φ0, hΦ0⟩ := i5 φ hφbd ψH
  let G' (x : z6 K'.faces) : aq 3 :=
    gB ⟨foldH (gH.symm (Φ0 x)).1, (hfold_μ _).trans_le (gH.symm (Φ0 x)).2.1⟩
  have hu_B {x : z6 K'.faces} (hx : x ∈ B) : (gH.symm (Φ0 x)).1 = bmap x.1 := by
    rw [show Φ0 x = gH ⟨bmap x.1, (hbmap hx).1⟩ from xQ (hΦ0 x hx), gH.symm_apply_apply]
  have hB_of {x : z6 K'.faces}
      (ho : (gH.symm (Φ0 x)).1 2 = 0 ∨ w1 (gH.symm (Φ0 x)).1 = 1) : x ∈ B := by
    set y := ψH.symm ⟨(Φ0 x).1, mem_sphere_zero_iff_norm.mpr
      (by rw [← gH.apply_symm_apply (Φ0 x)]; exact (hgH _).mpr ho)⟩
    exact Φ0.injective (xQ
      ((hΦ0 y.1 y.2).trans (congrArg Subtype.val (ψH.apply_symm_apply _)))) ▸ y.2
  let qMap (x : V → ℝ) (w : W) : ℝ := ∑ v with q v = w, x v
  have hq_map {s x} (hx : x ∈ y1 s) : qMap x ∈ y1 (s.image q) :=
    ⟨fun _ => sum_nonneg fun v _ => hx.1 v, fun _ hw =>
       let ⟨v, hv, hxv⟩ := exists_ne_zero_of_sum_ne_zero hw
       (fQ hv).2 ▸ mem_image_of_mem q (hx.2.1 v hxv),
     by rw [sum_congr rfl fun _ _ => (sum_subset (filter_subset_filter _ (subset_univ s))
          fun _ hv hn => v6 hx (by simp_all)).symm,
          sum_fiberwise_of_maps_to fun _ => mem_image_of_mem q, hx.2.2]⟩
  have hq_lift {s y} (hs : s ∈ K'.faces) (hy : y ∈ y1 (s.image q)) : ∃ x ∈ y1 s, qMap x = y := by
    have hinj : Set.InjOn q s := fun u hu v hv e => (hqinj u v e).resolve_right fun o => hnr₁₂ <|
      hfs'.2 s hs {r₁, r₂} (insert_subset_iff.mpr <| o.elim
        (fun ⟨e1, e2⟩ => ⟨e1 ▸ hu, by simpa using e2 ▸ hv⟩)
        fun ⟨e1, e2⟩ => ⟨e2 ▸ hv, by simpa using e1 ▸ hu⟩) (by simp)
    refine ⟨fun v => if v ∈ s then y (q v) else 0,
      ⟨fun v => by by_cases m : v ∈ s <;> simp [m, hy.1],
       fun _ hv => by_contra fun m => hv (if_neg m),
       by rw [sum_congr rfl fun _ m => if_pos m, ← sum_image hinj, hy.2.2]⟩, funext fun w => ?_⟩
    dsimp only [qMap]; by_cases hw : w ∈ s.image q
    · obtain ⟨v₀, hv₀, rfl⟩ := mem_image.mp hw; rw [sum_eq_single v₀, if_pos hv₀]
      · exact fun _ hv ne => if_neg fun m => ne (hinj m hv₀ (fQ hv).2)
      · simp
    · exact (sum_eq_zero fun v hv => if_neg fun m => hw (by
        rw [← (fQ hv).2]; exact mem_image_of_mem q m)).trans (v6 hy hw).symm
  have hv_ne (x : V → ℝ) {v} (n1 : v ≠ r₁) (n2 : v ≠ r₂) : qMap x (q v) = x v :=
    sum_eq_single v (fun u hu ne => by rcases hqinj u v (fQ hu).2 with
      rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> contradiction) (by simp)
  have hv_r (x : V → ℝ) : qMap x (q r₁) = x r₁ + x r₂ :=
    (congrArg (∑ v ∈ ·, x v) (Finset.ext fun v => by
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun h => by rcases hqinj v r₁ h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp,
        by rintro (rfl | rfl) <;> simp [hqr]⟩)).trans (sum_pair hr₁₂)
  have hfib (x₁ x₂ : z6 K'.faces) : G' x₁ = G' x₂ ↔ qMap x₁.1 = qMap x₂.1 := by
    set u₁ := gH.symm (Φ0 x₁); set u₂ := gH.symm (Φ0 x₂)
    rw [show G' x₁ = G' x₂ ↔ foldH u₁.1 = foldH u₂.1 from
      ⟨fun h => congrArg Subtype.val (gB.injective h), fun h => congrArg gB (xQ h)⟩,
      hfold_fib u₁.1 u₁.2 u₂.1 u₂.2]
    refine ⟨?_, fun he => ?_⟩
    · rintro (he | ⟨z1, z2, ey, ex⟩); · rw [Φ0.injective (gH.symm.injective (xQ he))]
      have htop {x} (hz : (gH.symm (Φ0 x)).1 2 = 0) : x.1 ∈ TU ∧ (gH.symm (Φ0 x)).1 = bmap x.1 :=
        have hxB := hB_of (.inl hz)
        ⟨by_contra fun hT => hnotT hxB hT
          (by rw [hu_B hxB] at hz; simpa [bmap, bz, hT, w6] using hz), hu_B hxB⟩
      obtain ⟨t1, e1⟩ := htop z1; obtain ⟨t2, e2⟩ := htop z2
      rw [← (hTU t1).2.1, ← (hTU t2).2.1, show aff x₁.1 = (-(aff x₂.1).1, (aff x₂.1).2) from
        Prod.ext (by rwa [e1, e2] at ex) (by rwa [e1, e2] at ey)]; ext w
      by_cases hw : w = q r₁; · simp [hw, hv_r, unT, hr₁₂.symm, add_comm]
      exact sum_congr rfl fun v hv => by
        have e := (fQ hv).2
        simp [unT, show v ≠ r₁ by rintro rfl; exact hw e.symm,
          show v ≠ r₂ by rintro rfl; exact hw (hqr.trans e).symm]
    · have hoth {v} (n1 : v ≠ r₁) (n2 : v ≠ r₂) : x₁.1 v = x₂.1 v := by
        rw [← hv_ne x₁.1 n1 n2, ← hv_ne x₂.1 n1 n2, he]
      have hsr : x₁.1 r₁ + x₁.1 r₂ = x₂.1 r₁ + x₂.1 r₂ := by rw [← hv_r x₁.1, ← hv_r x₂.1, he]
      by_cases hr : x₁.1 r₁ = x₂.1 r₁
      · exact .inl (congrArg (fun x => (gH.symm (Φ0 x)).1) (xQ (funext fun v =>
          if c1 : v = r₁ then c1 ▸ hr else if c2 : v = r₂ then by rw [c2]; linarith
          else hoth c1 c2)))
      · obtain ⟨n1, s₁, hs₁, sp₁, m1⟩ := x₁.2; obtain ⟨n2, s₂, hs₂, sp₂, m2⟩ := x₂.2
        have g1 := hno12 hs₁ ⟨n1, sp₁, m1⟩; have g2 := hno12 hs₂ ⟨n2, sp₂, m2⟩
        have hed {s : Finset V} {x : V → ℝ} {u r} (hs : s ∈ K'.faces) (sp : ∀ w, x w ≠ 0 → w ∈ s)
            (pu : x u ≠ 0) (pr : x r ≠ 0) : ({u, r} : Finset V) ∈ K'.faces :=
          hfs'.2 _ hs _ (by simp [insert_subset_iff, sp _ pu, sp _ pr]) (by simp)
        have hcr : x₁.1 r₁ = 0 ∧ x₂.1 r₂ = 0 ∨ x₁.1 r₂ = 0 ∧ x₂.1 r₁ = 0 := by
          rcases g1 with z1 | z1 <;> rcases g2 with z2 | z2 <;>
            first | exact .inl ⟨z1, z2⟩ | exact .inr ⟨z1, z2⟩ | exact (hr (by linarith)).elim
        have hsp4 {v} (hv : x₁.1 v ≠ 0 ∨ x₂.1 v ≠ 0) : v ∈ Q4 := by
          by_cases c : v = r₁ ∨ v = r₂; · rcases c with rfl | rfl <;> simp [Q4]
          obtain ⟨c1, c2⟩ := not_or.mp c; have p1 : x₁.1 v ≠ 0 := hv.elim id (hoth c1 c2 ▸ ·)
          have p2 : x₂.1 v ≠ 0 := hoth c1 c2 ▸ p1
          rcases hcr.elim (fun ⟨_, _⟩ => hcommon v (hed hs₂ sp₂ p2 fun _ => hr (by linarith))
              (hed hs₁ sp₁ p1 fun _ => hr (by linarith)))
            (fun ⟨_, _⟩ => hcommon v (hed hs₁ sp₁ p1 fun _ => hr (by linarith))
              (hed hs₂ sp₂ p2 fun _ => hr (by linarith))) with rfl | rfl <;> simp [Q4]
        have t1 := hspTU ⟨n1, sp₁, m1⟩ (fun _ h => hsp4 (.inl h)) g1
        have t2 := hspTU ⟨n2, sp₂, m2⟩ (fun _ h => hsp4 (.inr h)) g2
        rw [hu_B (x := x₁) (hFeq.mpr (.inl t1)), hu_B (x := x₂) (hFeq.mpr (.inl t2))]
        refine .inr ⟨if_pos t1, if_pos t2, ?_, ?_⟩
        · change (aff x₁.1).2 = (aff x₂.1).2
          rw [(hTU t1).1, (hTU t2).1, hoth har₁ har₂, hoth hbr₁ hbr₂]
        · change (aff x₁.1).1 = -(aff x₂.1).1
          rw [(hTU t1).1, (hTU t2).1]; rcases hcr with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp <;> linarith
  let Q (x : z6 K'.faces) : z6 K.faces := ⟨qMap x.1, let ⟨h1, s, hs, h2, h3⟩ := x.2
    (pq _).symm ▸ Set.mem_biUnion (hKf ▸ mem_image_of_mem _ hs) (hq_map ⟨h1, h2, h3⟩)⟩
  have hQs : Function.Surjective Q := fun y => by
    obtain ⟨h1, _, ht, h2, h3⟩ := y.2; obtain ⟨s, hs, rfl⟩ := mem_image.mp (hKf ▸ ht)
    obtain ⟨x, hxs, e⟩ := hq_lift hs ⟨h1, h2, h3⟩
    exact ⟨⟨x, hxs.1, s, hs, hxs.2⟩, xQ e⟩
  let H0 (y : z6 K.faces) : aq 3 := G' (hQs y).choose
  have hHQ (x) : H0 (Q x) = G' x := (hfib _ _).mpr (congrArg Subtype.val (hQs (Q x)).choose_spec)
  have hHc : Continuous H0 := continuous_iff_isClosed.mpr fun S hS =>
    show IsClosed (H0 ⁻¹' S) from (Set.ext fun y => ⟨fun hy => ⟨_, hy, (hQs y).choose_spec⟩,
      by rintro ⟨x, hx, rfl⟩; change H0 (Q x) ∈ S; rwa [hHQ]⟩ :
      H0 ⁻¹' S = Q '' (G' ⁻¹' S)) ▸ ((hS.preimage (gB.continuous.comp ((hfold_c.comp
        (continuous_subtype_val.comp (gH.symm.continuous.comp Φ0.continuous))).subtype_mk _)))
        |>.isCompact.image ((continuous_pi fun w => continuous_finsetSum _ fun v _ =>
          (continuous_apply v).comp continuous_subtype_val).subtype_mk _)).isClosed
  have hnD (z : z6 K'.faces) : ‖(G' z).1‖ = 1 ↔ z.1 ∈ RD := by
    rw [hgB ⟨foldH _, _⟩, hfold_μ]; refine ⟨fun h1 => ?_, fun hzD => ?_⟩
    · have hzB := hB_of (.inr h1); refine (hFeq.mp hzB).elim (fun hzT => ?_) id
      rw [hu_B hzB] at h1; simp only [bmap, bz, hzT, ↓reduceIte, jy] at h1
      obtain ⟨y, hyD, hay⟩ := hD_surj _ h1.le; change aff y = aff z.1 at hay
      exact hT_inj hzT (hD_bd hyD (hay.symm ▸ h1)) hay.symm ▸ hyD
    · have hzB : z ∈ B := hFeq.mpr (.inr hzD); rw [hu_B hzB]
      exact if hzT : z.1 ∈ TU then by simpa [bmap, bz, hzT, jy] using hTD hzT hzD
        else (hbmap hzB).2.resolve_left fun e =>
          hnotT hzB hzT (by simpa [bmap, bz, hzT, w6] using e)
  refine fz.mpr ⟨⟨K.nonempty_of_mem, K.down_closed⟩,
    cw.mpr fun s ⟨_, ht, hs, hst⟩ => let ⟨t, htD, e⟩ := mem_image.mp ht
      K.down_closed _ (hKf ▸ mem_image_of_mem _ (hDK' htD)) s (e ▸ hst) hs,
    xq (uz _) H0 hHc ⟨fun y₁ y₂ h => (hQs y₁).choose_spec.symm.trans
      ((xQ ((hfib _ _).mp h)).trans (hQs y₂).choose_spec), fun w =>
      let ⟨u, hu, hfu⟩ := hfold_surj _ (gB.symm w).2
      ⟨Q (Φ0.symm (gH ⟨u, hu⟩)), (hHQ _).trans (by
        dsimp [G']; simpa using (congrArg gB (xQ hfu)).trans (gB.apply_symm_apply w))⟩⟩,
    fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hQs y; change ‖(H0 (Q x)).1‖ = 1 ↔ _
  simp only [hHQ, v5, mem_image, exists_exists_and_eq_and]
  refine ⟨fun h1 => let ⟨t, ht, m⟩ := v5.mp ((hnD x).mp h1); ⟨t, ht, hq_map m⟩,
    fun ⟨t, htD, hqt⟩ => ?_⟩
  obtain ⟨z, hzt, hzx⟩ := hq_lift (hDK' htD) hqt
  have hzD : z ∈ RD := v5.mpr ⟨t, htD, hzt⟩
  have hzK := ww hFK' (hFeq.mpr (.inr hzD))
  exact (hfib ⟨z, hzK⟩ x).mpr hzx ▸ (hnD ⟨z, hzK⟩).mpr hzD
private def oq {n : ℕ} (C : Finset (Finset (Fin n))) : Finset (Finset (Fin (n + 1))) :=
  insert {Fin.last n} (C.image (fun s => s.image Fin.castSucc) ∪
     C.image (fun s => insert (Fin.last n) (s.image Fin.castSucc)))
private lemma o7 {n : ℕ} {C : Finset (Finset (Fin n))} {t : Finset (Fin (n + 1))} :
    t ∈ oq C ↔ t = {Fin.last n} ∨ (∃ s ∈ C, s.image Fin.castSucc = t) ∨
      ∃ s ∈ C, insert (Fin.last n) (s.image Fin.castSucc) = t := by simp [oq]
private lemma j9 {n : ℕ} (s : Finset (Fin n)) : Fin.last n ∉ s.image Fin.castSucc := by
  simp [Fin.castSucc_ne_last]
private def ax {n : ℕ} (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter (Fin.castSucc · ∈ s)
private lemma b6 {n : ℕ} (s : Finset (Fin n)) : ax (s.image Fin.castSucc) = s := by
  ext; simp [ax, (Fin.castSucc_injective n).eq_iff]
private lemma wz {n : ℕ} {s : Finset (Fin (n + 1))} (hs : Fin.last n ∉ s) :
    (ax s).image Fin.castSucc = s := by
  ext x; exact Fin.lastCases (iff_of_false (j9 _) hs)
    (fun _ => by simp [ax, (Fin.castSucc_injective n).eq_iff]) x
private def ow {n : ℕ} (K : FinSimplicialComplex (Fin n)) :
    FinSimplicialComplex (Fin (n + 1)) where
  faces := oq K.faces
  nonempty_of_mem s hs := by
    rcases o7.mp hs with rfl | ⟨t, ht, rfl⟩ | ⟨_, _, rfl⟩
    · exact singleton_nonempty _
    · exact (K.nonempty_of_mem t ht).image _
    · exact insert_nonempty _ _
  down_closed s hs r hrs hrne := by
    rw [o7] at hs ⊢
    by_cases hre : (r.erase (Fin.last n)).Nonempty
    · obtain ⟨t, ht, hsub⟩ : ∃ t ∈ K.faces, r.erase (Fin.last n) ⊆ t.image Fin.castSucc := by
        rcases hs with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · obtain ⟨x, hx⟩ := hre
          exact ((mem_erase.mp hx).1 (mem_singleton.mp (hrs (mem_of_mem_erase hx)))).elim
        · exact ⟨t, ht, (erase_subset _ r).trans hrs⟩
        · exact ⟨t, ht, fun _ m =>
            (mem_insert.mp (hrs (mem_of_mem_erase m))).resolve_left (mem_erase.mp m).1⟩
      have hi := wz (notMem_erase (Fin.last n) r)
      have hu := K.down_closed t ht (ax (r.erase (Fin.last n))) (by
          rw [← b6 t]; exact fun _ m => gQ ⟨mem_univ _, hsub (fQ m).2⟩)
        (nonempty_iff_ne_empty.mpr fun e => hre.ne_empty (by rw [← hi, e, image_empty]))
      exact if hl : Fin.last n ∈ r then .inr (.inr ⟨_, hu, by rw [hi, insert_erase hl]⟩)
        else .inr (.inl ⟨_, hu, hi.trans (erase_eq_of_notMem hl)⟩)
    · exact .inl (eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨hrne, fun x hx => by_contra fun h => hre ⟨x, mem_erase.mpr ⟨h, hx⟩⟩⟩)
private lemma jc {n d : ℕ} (K : FinSimplicialComplex (Fin n))
    (φ : geomRealization K ≃ₜ aq d) :
    Nonempty (geomRealization (ow K) ≃ₜ aq (d + 1)) := by
  set CK := ow K; set vn := Fin.last n; set vd := Fin.last d
  let initC (u : ai (d + 1)) : ai d := (WithLp.equiv 2 _).symm fun i => u i.castSucc
  let mkC (w : ai d) (s : ℝ) : ai (d + 1) := (WithLp.equiv 2 _).symm (Fin.lastCases s fun i => w i)
  have hci : Continuous initC := (EuclideanSpace.equiv _ ℝ).symm.continuous.comp <|
    continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous
  have cl := (EuclideanSpace.proj vd (𝕜 := ℝ)).continuous
  let μC (u : ai (d + 1)) : ℝ := max (-u vd) (2 * ‖initC u‖ + u vd)
  obtain ⟨gC, _⟩ := sw (Nat.succ_pos d) μC (cl.neg.max ((continuous_const.mul hci.norm).add cl))
    (fun t u ht => by
      simp only [μC, show initC (t • u) = t • initC u from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht, PiLp.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ht]; congr 1 <;> ring)
    (fun u hu => by_contra fun h => hu <| by
      obtain ⟨_, _⟩ := max_le_iff.mp (not_lt.mp h); have := norm_nonneg (initC u)
      have h0 := norm_eq_zero.mp (le_antisymm (by linarith) this)
      ext j; exact Fin.lastCases (by change u _ = 0; linarith) (fun i => congrArg (· i) h0) j)
  let Cset := {u : ai (d + 1) | μC u ≤ 1}
  let tc (u : Cset) : ℝ := (u.1 vd + 1) / 2
  have htc (u : Cset) : 0 ≤ tc u ∧ ‖initC u.1‖ ≤ 1 - tc u ∧ tc u ≤ 1 := by
    obtain ⟨_, _⟩ := max_le_iff.mp (show μC u.1 ≤ 1 from u.2); have := norm_nonneg (initC u.1)
    exact ⟨by dsimp [tc]; linarith, by dsimp [tc]; linarith, by dsimp [tc]; linarith⟩
  have hbm (u : Cset) (h : tc u < 1) : (1 - tc u)⁻¹ • initC u.1 ∈ aq d :=
    mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr h)),
        inv_mul_le_iff₀ (sub_pos.mpr h), mul_one]; exact (htc u).2.1
  let base (u : Cset) (h : tc u < 1) : geomRealization K := φ.symm ⟨_, hbm u h⟩
  let fwd (u : Cset) : Fin (n + 1) → ℝ := Fin.lastCases (tc u) fun i =>
    if h : tc u < 1 then (1 - tc u) * (base u h).1 i else 0
  have hsl (t : Finset (Fin n)) (f : Fin (n + 1) → ℝ) :
      ∑ j ∈ t.image Fin.castSucc, f j = ∑ i ∈ t, f i.castSucc :=
    sum_image fun _ _ _ _ h => Fin.castSucc_injective n h
  have hle1 {m : ℕ} {C : Finset (Finset (Fin m))} (z : z6 C) (v : Fin m) : z.1 v ≤ 1 :=
    let ⟨hnn, s, _, hsp, hsm⟩ := z.2
    if hv : v ∈ s then (single_le_sum (fun u _ => hnn u) hv).trans hsm.le
    else (v6 ⟨hnn, hsp, hsm⟩ hv).le.trans zero_le_one
  have hfm (u : Cset) : fwd u ∈ geomRealization CK := if h : tc u < 1 then
    let ⟨hnn, r, hr, hsp, hsm⟩ := (base u h).2
    ⟨Fin.lastCases (by simpa [fwd] using (htc u).1)
        fun i => by simpa [fwd, h] using mul_nonneg (sub_pos.mpr h).le (hnn i),
      _, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hr)),
      Fin.lastCases (fun _ => mem_insert_self _ _) fun i hi =>
        mem_insert_of_mem (mem_image_of_mem _ (hsp i fun e => hi (by simp [fwd, h, e]))),
      by simp [sum_insert (j9 r), hsl, fwd, h, ← mul_sum, hsm]⟩
    else have he := le_antisymm (htc u).2.2 (not_lt.mp h)
      ⟨Fin.lastCases (by simp [fwd, he]) fun _ => by simp [fwd, h], _, mem_insert_self _ _,
        Fin.lastCases (fun _ => by simp) fun _ hi => by simp [fwd, h] at hi, by simp [fwd, he]⟩
  have ct : Continuous tc := (((EuclideanSpace.proj vd (𝕜 := ℝ)).continuous.comp
    continuous_subtype_val).add continuous_const).div_const 2
  have hfc : Continuous fwd := continuous_pi <|
    Fin.lastCases (motive := fun j => Continuous (fwd · j)) (by simpa [fwd] using ct) fun i =>
    continuous_iff_continuousAt.mpr fun u => if h : tc u < 1 then
      have c1 : Continuous fun v : {v : Cset // tc v < 1} => 1 - tc v.1 :=
        continuous_const.sub (ct.comp continuous_subtype_val)
      (continuousOn_iff_continuous_domRestrict.mpr <| (c1.mul
        ((continuous_apply i).comp (continuous_subtype_val.comp (φ.symm.continuous.comp
          (((c1.inv₀ fun v => sub_ne_zero.mpr v.2.ne').smul
            (hci.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk
              fun v => hbm v.1 v.2))))).congr
        fun v => by simp [Set.domRestrict, fwd, v.2, base]).continuousAt
        ((isOpen_lt ct continuous_const).mem_nhds h)
    else continuousAt_iff.mpr fun ε hε => by
      obtain ⟨δ, hδ, hb⟩ := continuousAt_iff.mp ct.continuousAt ε hε
      refine ⟨δ, hδ, fun v hv => ?_⟩
      simp only [fwd, Fin.lastCases_castSucc, h, ↓reduceDIte, Real.dist_eq, sub_zero]
      split_ifs with hv1; swap; · simpa
      have hlt : |tc v - tc u| < ε := hb hv
      rw [le_antisymm (htc u).2.2 (not_lt.mp h), abs_lt] at hlt
      have hp := (sub_pos.mpr hv1).le; rw [abs_of_nonneg (mul_nonneg hp ((base v hv1).2.1 i))]
      linarith [mul_le_of_le_one_right hp (hle1 (base v hv1) i)]
  have hbij : Function.Bijective (fun u : Cset => (⟨fwd u, hfm u⟩ : geomRealization CK)) :=
    ⟨fun u₁ u₂ h => xQ <| by
      have hf := congrFun (congrArg Subtype.val h)
      have ht : tc u₁ = tc u₂ := by simpa [fwd] using hf (Fin.last n)
      have hi : initC u₁.1 = initC u₂.1 := if h1 : tc u₁ < 1 then
        have h2 : tc u₂ < 1 := ht ▸ h1; have hp := sub_ne_zero.mpr h2.ne'
        smul_right_injective _ (inv_ne_zero hp) <| by
          simpa [base, ht] using congrArg (fun x => (φ x).1)
            (show base u₁ h1 = base u₂ h2 from xQ <| funext fun i =>
              (mul_right_inj' hp).mp (by simpa [fwd, h1, h2, ht] using hf i.castSucc))
        else have z (u) (h : ¬ tc u < 1) : initC u.1 = 0 := norm_eq_zero.mp (le_antisymm
            (by linarith [(htc u).2.1]) (norm_nonneg _))
          (z u₁ h1).trans (z u₂ (ht ▸ h1)).symm
      ext j; exact Fin.lastCases (by dsimp [tc] at ht; linarith) (fun i => congrArg (· i) hi) j,
    fun y => by
      have him (w s) : initC (mkC w s) = w := by ext; simp [initC, mkC]
      have hlm (w s) : mkC w s vd = s := by simp [mkC, vd]
      obtain ⟨hnn, s, hs, hsp, hsm⟩ := y.2; set ty := y.1 vn
      by_cases hlt : ty < 1
      · have hp := sub_pos.mpr hlt
        obtain ⟨t, ht, hst⟩ : ∃ t ∈ K.faces, s ⊆ insert vn (t.image Fin.castSucc) := by
          rcases o7.mp hs with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · rw [sum_singleton] at hsm; linarith
          · exact ⟨t, ht, subset_insert _ _⟩
          · exact ⟨t, ht, Subset.rfl⟩
        have := (f7 ⟨hnn, hsp, hsm⟩ fun j hj => hst (hsp j hj)).2.2
        rw [sum_insert (j9 t), hsl] at this
        set x : geomRealization K := ⟨fun i => y.1 i.castSucc / (1 - ty),
          fun _ => div_nonneg (hnn _) hp.le, t, ht, fun i hi => by
            simpa [vn, (Fin.castSucc_injective n).eq_iff, Fin.castSucc_ne_last i] using
              hst (hsp i.castSucc fun e => hi (by simp [e])), by
          rw [← sum_div, show ∑ i ∈ t, _ = 1 - ty by dsimp [ty, vn]; linarith, div_self hp.ne']⟩
        set u : Cset := ⟨mkC ((1 - ty) • (φ x).1) (2 * ty - 1),
          show μC _ ≤ 1 by simp only [μC, him, hlm, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
                           exact max_le (by linarith [hnn vn]) (by nlinarith [n5 (φ x)])⟩
        have htu : tc u = ty := by simp [tc, u, hlm]
        have hbu : base u (htu ▸ hlt) = x := φ.injective (xQ (by
          change (φ (φ.symm _)).1 = _; rw [φ.apply_symm_apply]
          change (1 - tc u)⁻¹ • initC (mkC _ _) = _; rw [htu, him, inv_smul_smul₀ hp.ne']))
        exact ⟨u, xQ <| funext <| Fin.lastCases (by simp [fwd, htu, ty, vn]) fun i => by
          dsimp only [fwd]; rw [Fin.lastCases_castSucc, dif_pos (htu ▸ hlt), hbu, htu]
          exact mul_div_cancel₀ _ hp.ne'⟩
      · have he := le_antisymm (hle1 y vn) (not_lt.mp hlt)
        refine ⟨⟨mkC 0 1, show μC _ ≤ 1 by simp [μC, him, hlm]⟩, xQ <| funext <|
          Fin.lastCases (by simpa [fwd, tc, hlm, vn] using he.symm) fun i => ?_⟩
        simp only [fwd, show tc ⟨mkC 0 1, _⟩ = 1 by simp [tc, hlm], lt_irrefl, ↓reduceDIte,
          Fin.lastCases_castSucc]
        exact (if m : i.castSucc ∈ s then (sum_eq_zero_iff_of_nonneg fun k _ => hnn k).mp
          (by linarith [add_sum_erase s y.1 (hsp _ (by linarith))]) _
          (mem_erase.mpr ⟨Fin.castSucc_ne_last i, m⟩) else v6 ⟨hnn, hsp, hsm⟩ m).symm⟩
  have := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ai (d + 1)) 1)
  have := gC.symm.compactSpace
  exact ⟨((hfc.subtype_mk _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)).symm.trans gC⟩
private lemma jd {n d : ℕ} (hd : 1 ≤ d) (K : FinSimplicialComplex (Fin n))
    (hball : IsSimplicialBall d K) (hnoInt : HasNoInteriorVertices d K)
    {σ : Finset (Fin n)} (hσ : σ ∈ boundaryFacets d K)
    (hcol : CollapsesTo K.faces ((boundary d K).erase σ))
    (hnotHC : ¬ IsHochsterConstructible d K) :
    let CK := ow K
    let σ' := insert (Fin.last n) (σ.image Fin.castSucc)
    IsSimplicialBall (d + 1) CK ∧ HasNoInteriorVertices (d + 1) CK ∧
    σ' ∈ boundaryFacets (d + 1) CK ∧ CollapsesTo CK.faces ((boundary (d + 1) CK).erase σ') ∧
    ¬ IsHochsterConstructible (d + 1) CK ∧ (CK.faces.filter fun t => t.card = d + 2).card =
      (K.faces.filter fun t => t.card = d + 1).card := by
  intro CK σ'; let _ := hnoInt; set v₀ := Fin.last n
  have hmax {s} (hs : s ∈ K.faces) : ∃ m ∈ K.faces, m.card = d + 1 ∧ s ⊆ m :=
    let ⟨m, hm, hmx⟩ := (K.faces.filter (s ⊆ ·)).exists_max_image card
      ⟨s, gQ ⟨hs, Subset.rfl⟩⟩
    let ⟨hmK, hsm⟩ := fQ hm
    ⟨m, hmK, hball.1.2 m ⟨hmK, fun t ht hmt =>
      eq_of_subset_of_card_le hmt (hmx t (gQ ⟨ht, hsm.trans hmt⟩))⟩, hsm⟩
  let ag (s : Finset (Fin n)) := s.image Fin.castSucc
  let cone1 (s : Finset (Fin n)) := insert v₀ (ag s)
  have hcsub {s r} : cone1 s ⊆ cone1 r ↔ s ⊆ r := ⟨fun h i hi => by
    simpa [cone1, ag, v₀, (Fin.castSucc_injective n).eq_iff, Fin.castSucc_ne_last i] using
      h (mem_insert_of_mem (mem_image_of_mem _ hi)),
    fun h => insert_subset_insert _ (image_subset_image h)⟩
  have hcinj : Function.Injective cone1 :=
    fun _ _ h => sQ (hcsub.mp h.subset) (hcsub.mp h.superset)
  have hcl (s) : (ag s).card = s.card := card_image_of_injective s (Fin.castSucc_injective n)
  have hcc (s) : (cone1 s).card = s.card + 1 := by
    rw [card_insert_of_notMem (j9 s), hcl]
  have hne_a {s} (hs : s ∈ K.faces) : cone1 s ≠ {v₀} := fun e =>
    let ⟨i, hi⟩ := K.nonempty_of_mem _ hs
    Fin.castSucc_ne_last i (mem_singleton.mp (e ▸ mem_insert_of_mem (mem_image_of_mem _ hi)))
  let fr (A : Finset (Finset (Fin n))) := insert {v₀} (K.faces.image ag ∪ A.image cone1)
  have hml {s} (hs : s ∈ K.faces) : ag s ∈ CK.faces :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hs))
  have hmc {A s} (hs : s ∈ A) : cone1 s ∈ fr A :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hs))
  have htop : CK.faces.filter (·.card = d + 2) = (K.faces.filter (·.card = d + 1)).image cone1 := by
    ext t; simp only [mem_filter, mem_image, show CK.faces = oq K.faces from rfl, o7]
    refine ⟨?_, by rintro ⟨s, ⟨hs, hc⟩, rfl⟩; exact ⟨.inr (.inr ⟨s, hs, rfl⟩), by rw [hcc, hc]⟩⟩
    rintro ⟨rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, hc⟩
    · rw [card_singleton] at hc; omega
    · obtain ⟨_, _, _, hsm⟩ := hmax hs; have := card_le_card hsm; rw [hcl] at hc; omega
    · rw [hcc] at hc; exact ⟨s, ⟨hs, by omega⟩, rfl⟩
  have hcnt (s) : (CK.faces.filter fun t => t.card = d + 2 ∧ cone1 s ⊆ t).card =
      (K.faces.filter fun r => r.card = d + 1 ∧ s ⊆ r).card := by
    rw [← filter_filter, htop, filter_image, card_image_of_injective _ hcinj]
    simp only [hcsub, filter_filter]
  have hbdF : boundaryFacets (d + 1) CK =
      (K.faces.filter (·.card = d + 1)).image ag ∪ (boundaryFacets d K).image cone1 := by
    ext t; simp only [boundaryFacets, mem_filter, mem_union, mem_image]
    refine ⟨fun ⟨ht, hc, h1⟩ => ?_, ?_⟩
    · rcases o7.mp ht with rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · rw [card_singleton] at hc; omega
      · exact .inl ⟨s, ⟨hs, hcl s ▸ hc⟩, rfl⟩
      · exact .inr ⟨s, ⟨hs, by rw [hcc] at hc; omega, hcnt s ▸ h1⟩, rfl⟩
    · rintro (⟨s, ⟨hs, hc⟩, rfl⟩ | ⟨s, ⟨hs, hc, h1⟩, rfl⟩)
      · refine ⟨hml hs, by rw [hcl, hc], card_eq_one.mpr ⟨cone1 s, Finset.ext fun r => ?_⟩⟩
        simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hr, hrc, hsr⟩ =>
            let ⟨u, hu, e⟩ := mem_image.mp (htop ▸ gQ ⟨hr, hrc⟩)
            e ▸ congrArg cone1 (eq_of_subset_of_card_le
              (hcsub.mp (insert_subset (by simp [cone1]) (e ▸ hsr)))
              (by rw [(fQ hu).2, hc])).symm,
          fun e => e ▸ ⟨hmc hs, by rw [hcc, hc], subset_insert _ _⟩⟩
      · exact ⟨hmc hs, by rw [hcc, hc], by rw [hcnt, h1]⟩
  have hbd : boundary (d + 1) CK = fr (boundary d K) := Finset.ext fun t => by
    simp only [boundary, fr, mem_filter, hbdF, mem_union, mem_insert, mem_image]
    refine ⟨?_, by rintro (rfl | ⟨s, hs, rfl⟩ | ⟨s, ⟨hs, u, hu, hsu⟩, rfl⟩)
                   · exact ⟨mem_insert_self _ _, σ', .inr ⟨σ, hσ, rfl⟩, by simp [σ', v₀]⟩
                   · obtain ⟨m, hm, hm1, hsm⟩ := hmax hs
                     exact ⟨hml hs, _, .inl ⟨m, ⟨hm, hm1⟩, rfl⟩, image_subset_image hsm⟩
                   · exact ⟨hmc hs, _, .inr ⟨u, hu, rfl⟩, hcsub.mpr hsu⟩⟩
    rintro ⟨ht, _, (⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩), htr⟩ <;>
      rcases o7.mp ht with rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
      first | exact .inl rfl | exact .inr (.inl ⟨s, hs, rfl⟩) |
        exact .inr (.inr ⟨s, ⟨hs, u, hu, hcsub.mp htr⟩, rfl⟩) |
        exact (j9 u (htr (by simp))).elim
  have hfre {A a} (ha : a ∈ K.faces) : fr (A.erase a) = (fr A).erase (cone1 a) := by
    ext; simp only [fr, mem_erase, mem_insert, mem_union, mem_image]
    exact ⟨by rintro (rfl | ⟨r, hr, rfl⟩ | ⟨r, ⟨ne, hr⟩, rfl⟩)
              · exact ⟨(hne_a ha).symm, .inl rfl⟩
              · exact ⟨fun e => j9 r (by dsimp only [ag] at e; rw [e]; exact mem_insert_self _ _),
                  .inr (.inl ⟨r, hr, rfl⟩)⟩
              · exact ⟨ne ∘ @hcinj _ _, .inr (.inr ⟨r, hr, rfl⟩)⟩,
      fun ⟨ne, o⟩ => o.imp id (Or.imp id fun ⟨r, hr, e⟩ => ⟨r, ⟨fun c => ne (c ▸ e.symm), hr⟩, e⟩)⟩
  have hrtg {A B} (h : CollapsesTo A B) : A ⊆ K.faces → CollapsesTo (fr A) (fr B) := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => .refl
    | head h1 _ ih =>
      intro hAK; obtain ⟨a, ha, b, hb, hab, hcb, huniq, rfl⟩ := h1
      refine .head ⟨cone1 a, hmc ha, cone1 b, hmc hb,
        Finset.ssubset_iff_subset_ne.mpr ⟨hcsub.mpr hab.subset, hab.ne ∘ @hcinj _ _⟩,
        by rw [hcc, hcc, hcb], fun ρ hρ hsub => ?_, by rw [← hfre (hAK hb), ← hfre (hAK ha)]⟩
        (ih fun _ m => hAK (mem_of_mem_erase (mem_of_mem_erase m)))
      rcases by simpa only [fr, mem_insert, mem_union, mem_image] using hρ with
        rfl | ⟨r, _, rfl⟩ | ⟨r, hr, rfl⟩
      · exact (hne_a (hAK ha) (sQ hsub.subset (by simp [cone1]))).elim
      · exact (j9 r (hsub.subset (mem_insert_self _ _))).elim
      · exact congrArg cone1 (huniq r hr (Finset.ssubset_iff_subset_ne.mpr
          ⟨hcsub.mp hsub.subset, fun e => hsub.ne (e ▸ rfl)⟩))
  refine ⟨⟨⟨⟨_, mem_insert_self _ _⟩, fun t ⟨ht, hmx⟩ => by
      rcases o7.mp ht with rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · obtain ⟨s₀, hs₀⟩ := hball.1.1
        exact (hne_a hs₀ (hmx _ (hmc hs₀) (by simp [cone1, v₀])).symm).elim
      · exact (j9 s (hmx _ (hmc hs) (subset_insert _ _) ▸ mem_insert_self _ _)).elim
      · obtain ⟨m, hm, hm1, hsm⟩ := hmax hs; rw [hmx _ (hmc hm) (hcsub.mpr hsm), hcc, hm1]⟩,
      let ⟨φ⟩ := hball.2; jc K φ⟩,
    Fin.lastCases (fun _ => hbd ▸ mem_insert_self _ _) fun i hv => by
      obtain ⟨s, hs, his⟩ := mem_biUnion.mp hv; rw [hbd]
      rcases o7.mp hs with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact (Fin.castSucc_ne_last i (mem_singleton.mp his)).elim
      all_goals exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨{i}, K.down_closed t ht _
        (by simpa [(Fin.castSucc_injective n).eq_iff, Fin.castSucc_ne_last i] using his) (by simp),
        by simp [ag]⟩)),
    hbdF ▸ mem_union_right _ (mem_image_of_mem cone1 hσ),
    by rw [hbd, ← hfre (fQ hσ).1]; exact hrtg hcol Subset.rfl, fun hHC => hnotHC <| by
      have hlk : y0 CK.faces v₀ = K.faces.image ag := Finset.ext fun t => by
        rw [y3 ⟨CK.nonempty_of_mem, CK.down_closed⟩,
          show insert v₀ t ∈ CK.faces ↔ _ from o7, mem_image]
        exact ⟨by rintro ⟨ht, ⟨x, hx⟩, e | ⟨s, _, e⟩ | ⟨s, hs, e⟩⟩
                  · exact (ht ((mem_singleton.mp (e ▸ mem_insert_of_mem hx) : x = v₀) ▸ hx)).elim
                  · exact (j9 s (e ▸ mem_insert_self _ _)).elim
                  · exact ⟨s, hs, by simpa [erase_insert ht, erase_insert (j9 s),
                      v₀] using congrArg (·.erase v₀) e⟩,
          by rintro ⟨s, hs, rfl⟩; exact ⟨j9 s, (K.nonempty_of_mem s hs).image _,
               .inr (.inr ⟨s, hs, rfl⟩)⟩⟩
      have hinj {t₁ t₂} (n1 : v₀ ∉ t₁) (n2 : v₀ ∉ t₂) (e : ax t₁ = ax t₂) :
          t₁ = t₂ := by rw [← wz n1, ← wz n2, e]
      have hint {X Y : Finset (Finset (Fin (n + 1)))} (h : ∀ t ∈ X ∪ Y, v₀ ∉ t) :
          X.image ax ∩ Y.image ax = (X ∩ Y).image ax :=
        sQ (fun _ hr => by
          obtain ⟨t₁, m₁, rfl⟩ := mem_image.mp (mem_inter.mp hr).1
          obtain ⟨t₂, m₂, e⟩ := mem_image.mp (mem_inter.mp hr).2
          exact mem_image_of_mem _ (mem_inter.mpr ⟨m₁, hinj (h _ (mem_union_left _ m₁))
            (h _ (mem_union_right _ m₂)) e.symm ▸ m₂⟩)) (image_inter_subset _ _ _)
      have hpull {m A} (h : IsHochsterConstructibleFaces m A) :
          (∀ t ∈ A, v₀ ∉ t) → IsHochsterConstructibleFaces m (A.image ax) := by
        induction h with
        | simplex s hs =>
          intro hno; have hns := hno s (mem_erase.mpr ⟨(card_pos.mp (by omega)).ne_empty, by simp⟩)
          exact (show (s.powerset.erase ∅).image ax = (ax s).powerset.erase ∅ from
            Finset.ext fun r => by
              simp only [mem_image, mem_erase, mem_powerset]
              exact ⟨by rintro ⟨t, ⟨ne, hts⟩, rfl⟩; exact ⟨fun e => ne (hinj (hns ∘ @hts _)
                  (notMem_empty _) (by simpa [ax] using e)), fun _ m =>
                    gQ ⟨mem_univ _, hts (fQ m).2⟩⟩,
                fun ⟨ne, hrs⟩ => ⟨ag r, ⟨((nonempty_iff_ne_empty.mpr ne).image _).ne_empty,
                  wz hns ▸ image_subset_image hrs⟩, b6 r⟩⟩) ▸
            .simplex _ (by rw [← hcl, show ag (ax s) = s from wz hns, hs])
        | union_zero _ _ hdj ih₁ ih₂ =>
          intro hno; rw [image_union]; exact .union_zero
            (ih₁ fun _ m => hno _ (mem_union_left _ m)) (ih₂ fun _ m => hno _ (mem_union_right _ m))
            (disjoint_iff_inter_eq_empty.mpr
              (by rw [hint hno, disjoint_iff_inter_eq_empty.mp hdj, image_empty]))
        | union_succ _ _ _ ih₁ ih₂ ih₁₂ =>
          intro hno; rw [image_union]; exact .union_succ
            (ih₁ fun _ m => hno _ (mem_union_left _ m)) (ih₂ fun _ m => hno _ (mem_union_right _ m))
            (hint hno ▸ ih₁₂ fun _ m => hno _ (mem_union_left _ (mem_inter.mp m).1))
      change IsHochsterConstructibleFaces d K.faces
      exact (show (K.faces.image ag).image ax = K.faces by ext; simp [ag, b6]) ▸
        hpull (hlk ▸ xw hHC (mem_insert_self _ _)) (by simp [ag, v₀, Fin.castSucc_ne_last]),
    by rw [htop, card_image_of_injective _ hcinj]⟩

end Topology

section StackAndLowDim

open Finset Relation
private structure a8 (n : ℕ) (_hn : 3 ≤ n) where
  K : FinSimplicialComplex (Fin n)
  pure3 : IsPure 3 K
  ballBd : v7 K.faces (boundaryFacets 3 K)
  amb : y7 K.faces
  noInt : HasNoInteriorVertices 3 K
  nfac : (K.faces.filter fun t => t.card = 4).card = n + 33
  vtx : vertices K = Finset.univ
  a : Fin n
  b : Fin n
  c : Fin n
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  ha3 : 3 ≤ a.1
  hb3 : 3 ≤ b.1
  hc3 : 3 ≤ c.1
  ht₀ : ({a, b, c} : Finset (Fin n)) ∈ boundaryFacets 3 K
  bd2 : ∀ x ∈ ({a, b, c} : Finset (Fin n)), ∀ y ∈ ({a, b, c} : Finset (Fin n)), x ≠ y →
    ∃ t ∈ (boundaryFacets 3 K).erase {a, b, c}, ({x, y} : Finset (Fin n)) ⊆ t
  allCol : ∀ σ ∈ boundaryFacets 3 K, CollapsesTo K.faces ((boundary 3 K).erase σ)
  ω : Finset (Fin n) → Finset (Fin n) → Equiv.Perm (Fin 3)
  flat : IsFlatConnection (K.faces \ triangleCycleFaces ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) ω
  bdTriv : IsGaugeTrivial
    (boundary 3 K \ triangleCycleFaces ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) ω
  notCyc : ¬ IsGaugeCyclic
    (K.faces \ triangleCycleFaces ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) ω
private lemma je {n : ℕ} {hn : 3 ≤ n} (S : a8 n hn) :
    ¬ IsHochsterConstructible 3 S.K := fun hHC =>
  S.notCyc (ed hHC S.amb (by intro h; cases h)
    (by intro h; cases h) (by intro h; cases h) S.flat S.bdTriv)
private lemma j7 {V d} {K : FinSimplicialComplex V} (hp : IsPure d K)
    {s : Finset V} (hs : s ∈ K.faces) : ∃ t ∈ K.faces, #t = d + 1 ∧ s ⊆ t := by
  by_cases hf : IsFacet K s
  · exact ⟨s, hs, hp.2 s hf, Subset.rfl⟩
  · obtain ⟨r, hr, hsr, ne⟩ : ∃ r ∈ K.faces, s ⊆ r ∧ s ≠ r := by simpa [IsFacet, hs] using hf
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsr, ne⟩); have := le_sup (f := card) hr
    obtain ⟨t, ht, hd, hrt⟩ := j7 hp hr; exact ⟨t, ht, hd, hsr.trans hrt⟩
termination_by K.faces.sup card - #s
private def ag {n} : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
  ⟨map Fin.castSuccEmb, map_injective _⟩
private lemma e7 {n} {C : Finset (Finset (Fin n))} (hC : y2 C) :
    y2 (C.map ag) :=
  ⟨fun _ h => by obtain ⟨s, hs, rfl⟩ := mem_map.mp h; exact (hC.1 s hs).map, fun _ h _ hr ne => by
    obtain ⟨q, hq, rfl⟩ := mem_map.mp h; obtain ⟨p, hp, rfl⟩ := subset_map_iff.mp hr
    exact mem_map_of_mem _ (hC.2 q hq p hp (map_nonempty.mp ne))⟩
private lemma yk {n} (C : Finset (Finset (Fin n))) :
    q3 3 (C.map ag) = (q3 3 C).map ag := by
  simp [q3, filter_map, Function.comp_def, ag]
private lemma jf {n} {C : Finset (Finset (Fin n))}
    (hC : y7 C) : y7 (C.map ag) := by
  have hpm (k) {A : Finset (Finset (Fin n))}
      (h1 : ∀ s ∈ q0 A k, #({t ∈ A | #t = k + 1 ∧ s ⊆ t}) ≤ 2)
      (h2 : ∀ α ⊆ q0 A (k + 1), q7 k α = ∅ → α = ∅) :
      (∀ s ∈ q0 (A.map ag) k, #({t ∈ A.map ag | #t = k + 1 ∧ s ⊆ t}) ≤ 2) ∧
      (∀ β ⊆ q0 (A.map ag) (k + 1), q7 k β = ∅ → β = ∅) :=
    ⟨fun _ hs => by
      obtain ⟨s, hs', rfl⟩ := by simpa [q0, filter_map, ag] using hs
      simpa [filter_map, Function.comp_def, ag] using h1 s (gQ hs'),
     fun β hβ h0 => by
      simp only [q0, filter_map] at hβ; obtain ⟨α, hα, rfl⟩ := subset_map_iff.mp hβ
      suffices α = ∅ by simp [this]
      refine h2 α (fun s h => by simpa [q0, Function.comp_def, ag] using hα h)
        (eq_empty_iff_forall_notMem.mpr fun p hp => notMem_empty (ag p) (h0 ▸ ?_))
      simpa [x6, filter_map, Function.comp_def, ag] using x6.mp hp⟩
  refine ⟨e7 hC.1, (hpm 3 hC.2.1 hC.2.2.1).1, (hpm 3 hC.2.1 hC.2.2.1).2, fun v hv => ?_⟩
  obtain ⟨r, hr, er⟩ := mem_map.mp hv
  obtain ⟨u, rfl⟩ := card_eq_one.mp (by simpa [ag] using congrArg card er)
  obtain rfl : u.castSucc = v := by simpa [ag] using er
  suffices y0 (C.map ag) u.castSucc = (y0 C u).map ag from
    this ▸ hpm 2 (hC.2.2.2 u hr).1 (hC.2.2.2 u hr).2
  rw [y0, y0, filter_map]; simp only [map_eq_image, image_image]; congr 1
  · funext; exact (map_erase _ _ _).symm
  · ext; rw [mem_filter, mem_filter]; simp [ag]
private lemma jg {n} {C F : Finset (Finset (Fin n))} (h : v7 C F) :
    v7 (C.map ag) (F.map ag) := by
  obtain ⟨hfs, hc, E, hF⟩ := h
  let u (x : Fin n → ℝ) (j : Fin (n + 1)) : ℝ := if h : j.1 < n then x ⟨j.1, h⟩ else 0
  let d (y : Fin (n + 1) → ℝ) : Fin n → ℝ := (· ∘ Fin.castSucc) y
  have hi {s} {y : Fin (n + 1) → ℝ} : y ∈ y1 (ag s) ↔ y (Fin.last n) = 0 ∧ d y ∈ y1 s :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨by_contra (by simpa [ag] using h2 _ ·), fun _ => h1 _,
      fun _ h => by simpa [ag] using h2 _ h, by simpa [d, ag] using h3⟩,
     fun ⟨h0, h1, h2, h3⟩ => ⟨Fin.lastCases h0.ge h1, Fin.lastCases (by simp [h0])
      fun i h => by simpa [ag] using h2 i h, by simpa [d, ag] using h3⟩⟩
  have hf {y} : y ∈ z6 (C.map ag) → y (Fin.last n) = 0 ∧ d y ∈ z6 C
    | ⟨h1, _, hs, h2⟩ => let ⟨s, hC, e⟩ := mem_map.mp hs
      let ⟨h0, g1, g2⟩ := hi.mp (e ▸ ⟨h1, h2⟩); ⟨h0, g1, s, hC, g2⟩
  have hl (x : Fin n → ℝ) : d (u x) = x := by ext; simp [u, d]
  refine ⟨e7 hfs, fun _ ⟨_, ht, ne, hr⟩ => ?_, Homeomorph.trans
    { toFun y := ⟨d y.1, (hf y.2).2⟩
      invFun x := ⟨u x.1, let ⟨h1, s, hs, h2⟩ := x.2; let m := hi.mpr ⟨by simp [u],
        (hl x.1).symm ▸ (⟨h1, h2⟩ : _ ∈ y1 s)⟩; ⟨m.1, _, mem_map_of_mem _ hs, m.2⟩⟩
      left_inv y := by ext j; cases j using Fin.lastCases <;> simp [u, d, (hf y.2).1]
      right_inv _ := xQ (hl _)
      continuous_toFun := (continuous_pi fun i =>
        (continuous_apply i.castSucc).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ => by
        dsimp [u]; split_ifs with g
        exacts [(continuous_apply (⟨_, g⟩ : Fin n)).comp continuous_subtype_val,
          continuous_const]) _ } E, fun y => ?_⟩
  · obtain ⟨t, ht', rfl⟩ := mem_map.mp ht; obtain ⟨p, hp, rfl⟩ := subset_map_iff.mp hr
    exact mem_map_of_mem _ (hc p ⟨t, ht', map_nonempty.mp ne, hp⟩)
  · change ‖(E ⟨_, (hf y.2).2⟩ : ai 3)‖ = 1 ↔ _; simp [hF, hi, (hf y.2).1]
private lemma b7 {V} [DecidableEq V] {k} {A β : Finset (Finset V)}
    {s e : Finset V} (hβ : β ⊆ insert s A) (hk : #e = k) (hs : e ⊆ s) (hA0 : ∀ t ∈ A, ¬ e ⊆ t)
    (hA : ∀ α ⊆ A, q7 k α = ∅ → α = ∅) (h0 : q7 k β = ∅) : β = ∅ :=
  if hm : s ∈ β then (notMem_empty e (h0 ▸ x6.mpr ⟨hk, by
    rw [show {t ∈ β | e ⊆ t} = {s} from sQ
      (fun t ht => mem_singleton.mpr <| (mem_insert.mp (hβ (fQ ht).1)).resolve_right
        fun h => hA0 t h (fQ ht).2)
      (singleton_subset_iff.mpr (gQ ⟨hm, hs⟩))]; simp⟩)).elim
  else hA β (fun t ht => (mem_insert.mp (hβ ht)).resolve_left fun eq => hm (eq ▸ ht)) h0
private lemma jh {V} [DecidableEq V] {A B R : Finset (Finset V)}
    (hno : ∀ p ∈ A, p ∉ B → ∀ ρ ∈ R, ¬ p ⊂ ρ) (hdj : Disjoint A R)
    (hcol : CollapsesTo A B) : CollapsesTo (A ∪ R) (B ∪ R) := by
  have hsb {X Y : Finset (Finset V)} (h : CollapsesTo X Y) : Y ⊆ X := by
    induction h with
    | refl => exact Subset.rfl
    | tail _ hs ih =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hs
      exact fun _ h => ih (mem_of_mem_erase (mem_of_mem_erase h))
  induction hcol using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head h1 hrest ih =>
    obtain ⟨p, hp, q, hq, hpq, hc, hu, rfl⟩ := h1
    have hpB : p ∉ B := fun h => (mem_erase.mp (hsb hrest h)).1 rfl
    exact .head ⟨p, mem_union_left _ hp, q, mem_union_left _ hq, hpq, hc,
      fun ρ hρ hs => (mem_union.mp hρ).elim (hu ρ · hs) fun h => (hno p hp hpB ρ h hs).elim, by
        rw [erase_union_distrib, erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hdj hq),
          erase_eq_of_notMem (disjoint_left.mp hdj hp)]⟩
      (ih (fun _ h => hno _ (mem_of_mem_erase (mem_of_mem_erase h)))
        (hdj.mono_left fun _ h => mem_of_mem_erase (mem_of_mem_erase h)))
private lemma ji {V} [DecidableEq V] {C : Finset (Finset V)} (hf : y2 C)
    {a b c v : V} (ht₀ : ({a, b, c} : Finset V) ∈ q3 3 C) (hv : ∀ s ∈ C, v ∉ s)
    (s4 : #({a, b, c, v} : Finset V) = 4)
    (hn : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ v ∧ b ≠ v ∧ c ≠ v)
    (hN : ∀ e ∈ ({{a, b, v}, {a, c, v}, {b, c, v}} : Finset (Finset V)),
      e ⊆ ({a, b, c, v} : Finset V) ∧ #e = 3 ∧ v ∈ e)
    (bN : q3 3 (C ∪ (({a, b, c, v} : Finset V).powerset.erase ∅)) =
      ({{a, b, v}, {a, c, v}, {b, c, v}} : Finset (Finset V)) ∪ (q3 3 C).erase {a, b, c})
    (al : ∀ S ∈ q3 3 C, CollapsesTo C ((q4 3 C).erase S))
    {S : Finset V}
    (hS : S ∈ q3 3 (C ∪ (({a, b, c, v} : Finset V).powerset.erase ∅))) :
    CollapsesTo (C ∪ (({a, b, c, v} : Finset V).powerset.erase ∅))
      ((q4 3 (C ∪ (({a, b, c, v} : Finset V).powerset.erase ∅))).erase S) := by
  set E : Finset V := {a, b, c}; set F : Finset V := {a, b, c, v}
  set C' := C ∪ (F.powerset.erase ∅); set N : Finset (Finset V) := {{a, b, v}, {a, c, v}, {b, c, v}}
  obtain ⟨tC, t3, _⟩ := fQ ht₀
  set R0 := {s ∈ F.powerset | v ∈ s ∧ s ≠ F}
  have dj : Disjoint C (insert F R0) := disjoint_left.mpr fun _ h g => hv _ h <|
    (mem_insert.mp g).elim (fun e => e ▸ by simp [F]) fun m => (fQ m).2.1
  have hsuE {u} (su : u ⊆ F) (nv : v ∉ u) : u ⊆ E := fun x hx => by
    rcases by simpa [F] using su hx with rfl | rfl | rfl | rfl <;> simp_all [E]
  have hC' : C' = C ∪ insert F R0 := by
    ext u; simp only [C', R0, mem_union, mem_erase, mem_powerset, mem_insert, mem_filter]
    exact ⟨fun h => h.elim .inl fun ⟨ne, su⟩ =>
        if vu : v ∈ u then .inr (if e : u = F then .inl e else .inr ⟨su, vu, e⟩)
        else .inl (hf.2 E tC u (hsuE su vu) (nonempty_iff_ne_empty.mpr ne)),
      fun h => h.elim .inl fun g => .inr (g.elim (fun e => ⟨e ▸ by simp [F], e.le⟩)
        fun ⟨su, vu, _⟩ => ⟨ne_empty_of_mem vu, su⟩)⟩
  have hD : q4 3 C' = (q4 3 C).erase E ∪ R0 := by
    have hM (u) : (∃ q ∈ N, u ⊆ q) ↔ u ⊆ F ∧ ¬ E ⊆ u := by
      have hsub (x y : V) : ({x, y, v} : Finset V) ⊆ F ↔ x ∈ F ∧ y ∈ F := by
        simp [F, insert_subset_iff]
      simp only [N, E, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
        insert_subset_iff, singleton_subset_iff]
      refine ⟨fun h => ?_, fun ⟨su, nE⟩ => ?_⟩
      · rcases h with h | h | h
        · exact ⟨h.trans ((hsub a b).mpr (by simp [F])), fun ⟨_, _, m⟩ => by
            have := h m; simp [hn.2.1.symm, hn.2.2.1.symm, hn.2.2.2.2.2] at this⟩
        · exact ⟨h.trans ((hsub a c).mpr (by simp [F])), fun ⟨_, m, _⟩ => by
            have := h m; simp [hn.1.symm, hn.2.2.1, hn.2.2.2.2.1] at this⟩
        · exact ⟨h.trans ((hsub b c).mpr (by simp [F])), fun ⟨m, _, _⟩ => by
            have := h m; simp [hn.1, hn.2.1, hn.2.2.2.1] at this⟩
      · by_cases ha : a ∈ u
        · by_cases hb : b ∈ u
          · have hc : c ∉ u := fun hc => nE ⟨ha, hb, hc⟩
            exact .inl fun x hx => by
              rcases by simpa [F] using su hx with rfl | rfl | rfl | rfl <;> simp_all
          · exact .inr (.inl fun x hx => by
              rcases by simpa [F] using su hx with rfl | rfl | rfl | rfl <;> simp_all)
        · exact .inr (.inr fun x hx => by
            rcases by simpa [F] using su hx with rfl | rfl | rfl | rfl <;> simp_all)
    ext u; simp only [q4, bN, R0, mem_union, mem_erase, mem_filter, mem_powerset,
      or_and_right, exists_or, hM]
    have uNe {h : u ∈ C'} : u.Nonempty :=
      (mem_union.mp h).elim (hf.1 u) fun m => nonempty_iff_ne_empty.mpr (mem_erase.mp m).1
    exact ⟨fun ⟨uC', g⟩ => g.elim (fun ⟨su, nE⟩ =>
        if vu : v ∈ u then .inr ⟨su, vu, fun e => nE (e ▸ by simp [E, F, insert_subset_iff])⟩
        else .inl ⟨fun e => nE e.ge, hf.2 E tC u (hsuE su vu) (uNe (h := uC')), E, ht₀, hsuE su vu⟩)
        fun ⟨q, ⟨ne, hq⟩, uq⟩ => .inl ⟨fun e => ne (eq_of_subset_of_card_le (e ▸ uq)
            (by rw [(fQ hq).2.1, t3])).symm,
          hf.2 q (fQ hq).1 u uq (uNe (h := uC')), q, hq, uq⟩,
      fun g => g.elim (fun ⟨ne, uC, q, hq, uq⟩ => ⟨mem_union_left _ uC,
          if e : q = E then .inl ⟨uq.trans (e ▸ by simp [E, F, insert_subset_iff]),
            fun s => ne (sQ (e ▸ uq) s)⟩
          else .inr ⟨q, ⟨e, hq⟩, uq⟩⟩)
        fun ⟨su, vu, nF⟩ => ⟨mem_union_right _ (mem_erase.mpr ⟨ne_empty_of_mem vu,
          mem_powerset.mpr su⟩), .inl ⟨su, fun s =>
          nF (eq_of_subset_of_card_le (by
              simp only [E, F, insert_subset_iff, singleton_subset_iff] at s ⊢
              exact ⟨s.1, s.2.1, s.2.2, vu⟩)
            (s4 ▸ card_le_card su)).symm⟩⟩⟩
  have cl {T} (hT : T ∈ q3 3 C) {R} (hR : R ⊆ insert F R0) (hnt : T = E → F ∉ R) :
      CollapsesTo (C ∪ R) ((q4 3 C).erase T ∪ R) :=
    jh (fun p hp hpB P hP hs => by
      have pF : p ⊆ F := hs.1.trans <| (mem_insert.mp (hR hP)).elim le_of_eq
        fun h => mem_powerset.mp (fQ h).1
      have pt : p ⊆ E := hsuE pF (hv p hp)
      obtain rfl : p = T := by_contra fun ne =>
        hpB (mem_erase.mpr ⟨ne, gQ ⟨hp, E, ht₀, pt⟩⟩)
      have e := eq_of_subset_of_card_le pt (by rw [(fQ hT).2.1, t3])
      refine (mem_insert.mp (hR hP)).elim (hnt e <| · ▸ hP) fun h => (fQ h).2.2 ?_
      refine sQ (mem_powerset.mp (fQ h).1) fun x hx => ?_
      rcases eq_or_ne x v with rfl | xv
      · exact (fQ h).2.1
      · exact hs.1 (e.symm ▸ hsuE (singleton_subset_iff.mpr hx) (by simp [xv.symm]) (by simp)))
      (dj.mono_right hR) (al T hT)
  have fr {A B T} (hT : T ∈ A) (hmS : F ∈ A) (hs : T ⊆ F) (h3 : #T = 3)
      (ho : ∀ P ∈ A, T ⊂ P → P ⊆ F) (hB : (A.erase F).erase T = B) : ElemCollapse A B :=
    ⟨T, hT, F, hmS, Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun e => by rw [e] at h3; omega⟩,
      by omega, fun _ r g => eq_of_subset_of_card_le (ho _ r g)
        (by have := card_lt_card g; omega), hB.symm⟩
  rcases mem_union.mp (bN ▸ hS) with hsN | hsC
  · obtain ⟨hss, hs3, hvs⟩ := hN S hsN
    refine .head (fr (B := C ∪ R0.erase S) (fQ hS).1 (by simp [C', F]) hss hs3
      (fun P hP hs => (mem_union.mp hP).elim (fun h => (hv P h (hs.1 hvs)).elim) fun h =>
        mem_powerset.mp (mem_erase.mp h).2)
      (by have nFR : F ∉ R0 := fun h => (fQ h).2.2 rfl
          rw [hC', erase_union_distrib, erase_union_distrib, erase_insert nFR,
            erase_eq_of_notMem fun h => hv F h (by simp [F]),
            erase_eq_of_notMem fun h => hv S h hvs])) ?_
    have nSB : S ∉ (q4 3 C).erase E := fun h => hv S (fQ (mem_of_mem_erase h)).1 hvs
    rw [hD, erase_union_distrib, erase_eq_of_notMem nSB]
    exact cl ht₀ (fun _ h => mem_insert_of_mem (mem_of_mem_erase h)) fun _ h =>
      (fQ (mem_of_mem_erase h)).2.2 rfl
  · obtain ⟨hns, hsB⟩ := mem_erase.mp hsC; have := (fQ hsB).1
    refine (hC' ▸ cl hsB Subset.rfl (hns · |>.elim)).tail (fr
      (mem_union_left _ (mem_erase.mpr ⟨hns.symm, gQ ⟨tC, E, ht₀, Subset.rfl⟩⟩))
      (by simp) (by simp [E, F, insert_subset_iff]) t3 (fun P hP hs => (mem_union.mp hP).elim
        (fun h => by
          obtain ⟨_, q, hq, hrq⟩ := fQ (mem_of_mem_erase h)
          have := card_lt_card (hs.trans_le hrq); rw [(fQ hq).2.1, t3] at this; omega)
        fun h => (mem_insert.mp h).elim le_of_eq (mem_powerset.mp ∘ And.left ∘ fQ))
      (by have nR (X) (hX : X ∈ C) : X ∉ R0 := fun h => hv X hX (fQ h).2.1
          have nFR : F ∉ R0 := fun h => (fQ h).2.2 rfl
          have nFB : F ∉ (q4 3 C).erase S := fun h =>
            hv F (fQ (mem_of_mem_erase h)).1 (by simp [F])
          rw [hD, erase_union_distrib, erase_union_distrib, erase_union_distrib, erase_insert nFR,
            erase_eq_of_notMem nFB, erase_eq_of_notMem (nR E tC),
            erase_eq_of_notMem (nR S ‹S ∈ C›), erase_right_comm]))
private lemma jl {V} [DecidableEq V] {C : Finset (Finset V)}
    (am : y7 C) {a b c v : V} (ht₀ : ({a, b, c} : Finset V) ∈ q3 3 C)
    (hv : ∀ s ∈ C, v ∉ s) :
    let Sn := ({a, b, c, v} : Finset V).powerset.erase ∅
    let C' := C ∪ Sn
    y7 C' ∧ C ∩ Sn = ({a, b, c} : Finset V).powerset.erase ∅ ∧
      q0 C' 4 = insert {a, b, c, v} (q0 C 4) ∧ q3 3 C' = insert {a, b, v} (insert {a, c, v}
        (insert {b, c, v} ((q3 3 C).erase {a, b, c}))) ∧
      ((∀ S ∈ q3 3 C, CollapsesTo C ((q4 3 C).erase S)) →
        ∀ S ∈ q3 3 C', CollapsesTo C' ((q4 3 C').erase S)) := by
  have hf := am.1; set E : Finset V := {a, b, c}; set F : Finset V := {a, b, c, v}
  obtain ⟨tC, t3, t1⟩ := fQ ht₀
  have hFE : F = insert v E := by
    ext x; simp only [F, E, mem_insert, mem_singleton]
    exact ⟨fun h => h.elim (.inr ∘ .inl) (·.elim (.inr ∘ .inr ∘ .inl)
        (·.elim (.inr ∘ .inr ∘ .inr) .inl)),
      fun h => h.elim (.inr ∘ .inr ∘ .inr) (·.elim .inl (·.elim (.inr ∘ .inl)
        (.inr ∘ .inr ∘ .inl)))⟩
  have s4 : #F = 4 := by rw [hFE, card_insert_of_notMem (hv E tC), t3]
  have hn : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ v ∧ b ≠ v ∧ c ≠ v := by
    have hvE := hv E tC; have c2 (x y : V) : #({x, y} : Finset V) ≤ 2 :=
      (card_insert_le x {y}).trans (by simp)
    exact ⟨by rintro rfl; have := c2 a c; simp only [E, insert_idem] at t3; omega,
      by rintro rfl; have := c2 a b; rw [show E = {a, b} by ext; simp [E, or_comm]] at t3; omega,
      by rintro rfl; have := c2 a b; rw [show E = {a, b} by ext; simp [E]] at t3; omega,
      by rintro rfl; exact hvE (by simp [E]), by rintro rfl; exact hvE (by simp [E]),
      by rintro rfl; exact hvE (by simp [E])⟩
  set C' := C ∪ (F.powerset.erase ∅)
  set N : Finset (Finset V) := {{a, b, v}, {a, c, v}, {b, c, v}}
  have hf1 : y2 C' := ⟨fun _ hs =>
       (mem_union.mp hs).elim (hf.1 _) fun h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1,
     fun _ hs _ hr ne => (mem_union.mp hs).elim (fun h => mem_union_left _ (hf.2 _ h _ hr ne))
       fun h => mem_union_right _ (mem_erase.mpr ⟨ne.ne_empty,
         mem_powerset.mpr (hr.trans (mem_powerset.mp (mem_erase.mp h).2))⟩)⟩
  have tp : q0 C' 4 = insert F (q0 C 4) := by
    ext t; simp only [q0, C', mem_filter, mem_insert, mem_union, mem_erase, mem_powerset]
    exact ⟨fun ⟨h, h4⟩ => h.elim (fun hC => .inr ⟨hC, h4⟩) fun ⟨_, ht⟩ =>
        .inl (eq_of_subset_of_card_le ht (s4.trans h4.symm).le),
      fun h => h.elim (fun e => ⟨.inr ⟨e ▸ (card_pos.mp (by omega)).ne_empty, e.le⟩, e ▸ s4⟩)
        fun ⟨hC, h4⟩ => ⟨.inl hC, h4⟩⟩
  have hN : ∀ e ∈ N, e ⊆ F ∧ #e = 3 ∧ v ∈ e := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
    simp only [N, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by simp [F, insert_subset_iff], by simp [h1, h4, h5], by simp⟩,
      ⟨by simp [F, insert_subset_iff], by simp [h2, h4, h6], by simp⟩,
      ⟨by simp [F], by simp [h3, h5, h6], by simp⟩⟩
  have tr {e} (hs : e ⊆ F) (h3 : #e = 3) : e = E ∨ e ∈ N := by
    have hnf : ¬ F ⊆ e := fun h => by have := card_le_card h; omega
    obtain ⟨q, hq, heq⟩ : ∃ q ∈ insert E N, e ⊆ q := by
      simp only [N, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
      by_cases hv' : v ∈ e
      · by_cases hc' : c ∈ e
        · by_cases hb' : b ∈ e
          · have ha' : a ∉ e := fun ha' => hnf (by simp [F, insert_subset_iff, ha', hb', hc', hv'])
            exact .inr (.inr (.inr fun x hx => by
              rcases by simpa only [F, mem_insert, mem_singleton] using hs hx with
                rfl | rfl | rfl | rfl
              exacts [(ha' hx).elim, by simp, by simp, by simp]))
          · exact .inr (.inr (.inl fun x hx => by
              rcases by simpa only [F, mem_insert, mem_singleton] using hs hx with
                rfl | rfl | rfl | rfl
              exacts [by simp, (hb' hx).elim, by simp, by simp]))
        · exact .inr (.inl fun x hx => by
            rcases by simpa only [F, mem_insert, mem_singleton] using hs hx with
              rfl | rfl | rfl | rfl
            exacts [by simp, by simp, (hc' hx).elim, by simp])
      · exact .inl fun x hx => by
          rcases by simpa only [F, mem_insert, mem_singleton] using hs hx with
            rfl | rfl | rfl | rfl
          exacts [by simp [E], by simp [E], by simp [E], (hv' hx).elim]
    exact (mem_insert.mp hq).imp (by rintro rfl; exact eq_of_subset_of_card_le heq (by omega))
      fun m => eq_of_subset_of_card_le heq (by rw [(hN q m).2.1, h3]) ▸ m
  have dg (e) : #({t ∈ C' | #t = 4 ∧ e ⊆ t}) =
      (if e ⊆ F then 1 else 0) + #({t ∈ C | #t = 4 ∧ e ⊆ t}) := by
    rw [← filter_filter, show {t ∈ C' | #t = 4} = _ from tp, filter_insert]; unfold q0
    split_ifs <;> simp [filter_filter, add_comm, show F ∉ C from (hv F · (by simp [F]))]
  have hQ {e} (h3 : #e = 3) (hp : 0 < #({t ∈ C | #t = 4 ∧ e ⊆ t})) : e ∈ C :=
    let ⟨_, h⟩ := card_pos.mp hp
    hf.2 _ (fQ h).1 e (fQ h).2.2 (card_pos.mp (by omega))
  have rg {e} (h3 : #e = 3) : #({t ∈ C' | #t = 4 ∧ e ⊆ t}) ≤ 2 := by
    rw [dg]; split_ifs with hs
    · rcases tr hs h3 with rfl | m
      · rw [t1]
      · rw [filter_eq_empty_iff.mpr fun t ht h => hv t ht (h.2 (hN e m).2.2)]; simp
    · exact if hp : 0 < _ then by simpa using am.2.1 e (gQ ⟨hQ h3 hp, h3⟩) else by omega
  have bN : q3 3 C' = N ∪ (q3 3 C).erase E := by
    ext e; simp only [q3, mem_filter, mem_union, mem_erase, dg]
    refine ⟨fun ⟨_, h3, h1⟩ => ?_, fun h => ?_⟩
    · split_ifs at h1 with hs
      · exact (tr hs h3).elim (fun eq => by rw [eq, t1] at h1; omega) .inl
      · rw [zero_add] at h1
        exact .inr ⟨fun eq => hs (eq ▸ hFE ▸ subset_insert v E), hQ h3 (by omega), h3, h1⟩
    · rcases h with m | ⟨ne, hC, h3, h1⟩
      · obtain ⟨eF, e3, ve⟩ := hN e m
        exact ⟨mem_union_right _ (mem_erase.mpr ⟨ne_empty_of_mem ve, mem_powerset.mpr eF⟩), e3,
          by rw [if_pos eF, filter_eq_empty_iff.mpr fun t ht g => hv t ht (g.2 ve)]; rfl⟩
      · exact ⟨mem_union_left _ hC, h3, by
          rw [if_neg fun hs => (tr hs h3).elim ne fun m => hv e hC (hN e m).2.2, zero_add, h1]⟩
  refine ⟨⟨hf1, fun _ h => rg (fQ h).2, fun Z hZ => b7
    (tp ▸ hZ) (hN _ (by simp [N])).2.1 (e := {a, b, v}) (by simp [F, insert_subset_iff])
    (fun _ h g => hv _ (fQ h).1 (g (by simp)))
    am.2.2.1, fun u hu => ⟨fun e he => ?_, fun G hG h0 => ?_⟩⟩,
    by ext s; simp only [mem_inter, mem_erase, mem_powerset]
       exact ⟨fun ⟨sC, ne, sF⟩ => ⟨ne, fun x hx =>
           (mem_insert.mp (hFE ▸ sF hx)).resolve_left fun eq => hv s sC (by rwa [eq] at hx)⟩,
         fun ⟨ne, sE⟩ => ⟨hf.2 E tC s sE (nonempty_iff_ne_empty.mpr ne), ne,
           sE.trans (hFE ▸ subset_insert v E)⟩⟩,
    tp, by rw [bN]; simp [N], fun al S hS => ?_⟩
  · obtain ⟨heL, he2⟩ := fQ he; have hue := ((y3 hf1).mp heL).1
    refine ((card_le_card (t := {s ∈ C' | #s = 4 ∧ insert u e ⊆ s}.image (·.erase u)) fun t ht =>
      ?_).trans card_image_le).trans (rg (by rw [card_insert_of_notMem hue, he2]))
    obtain ⟨htL, ht3, het⟩ := fQ ht; have ⟨g, _, r⟩ := (y3 hf1).mp htL
    exact mem_image.mpr ⟨_, gQ ⟨r, by rw [card_insert_of_notMem g, ht3],
      insert_subset_insert u het⟩, erase_insert g⟩
  · have sb : G ⊆ insert (F.erase u) (q0 (y0 C u) 3) := fun t ht => by
      have ⟨htL, ht3⟩ := fQ (hG ht); have ⟨g, ne, r⟩ := (y3 hf1).mp htL
      have h4 : _ ∈ q0 C' 4 := gQ ⟨r, by rw [card_insert_of_notMem g, ht3]⟩
      exact (mem_insert.mp (tp ▸ h4)).elim (by simp [← ·, erase_insert g]) fun hC =>
        mem_insert_of_mem (gQ ⟨(y3 hf).mpr ⟨g, ne, (fQ hC).1⟩, ht3⟩)
    have nv {t} (ht : t ∈ q0 (y0 C u) 3) : v ∉ insert u t :=
      hv _ ((y3 hf).mp (fQ ht).1).2.2
    rcases eq_or_ne u v with rfl | uv
    · exact b7 sb (card_pair hn.1)
        (by simp [F, insert_subset_iff, hn.2.2.2.1, hn.2.2.2.2.1]) (fun _ h _ => nv h (by simp))
        (fun _ hW _ => eq_empty_iff_forall_notMem.mpr fun _ h => nv (hW h) (by simp)) h0
    · by_cases ut : u ∈ E
      · obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem ut, t3]; omega)
        obtain ⟨wu, wt⟩ := mem_erase.mp hw
        exact b7 sb (card_pair (hv E tC <| · ▸ wt)) (e := {v, w})
          (by simp only [E, mem_insert, mem_singleton] at wt
              rcases wt with rfl | rfl | rfl <;> simp [insert_subset_iff, uv.symm, wu, F])
          (fun _ h g => nv h (mem_insert_of_mem (g (mem_insert_self v _))))
          (am.2.2.2 u (hf.2 E tC _ (by simpa) (by simp))).2 h0
      · have us : u ∉ F := by simp_all [F, E]
        exact (am.2.2.2 u ((mem_union.mp hu).resolve_right fun h =>
          us (mem_powerset.mp (mem_erase.mp h).2 (by simp)))).2 G (fun t ht => (mem_insert.mp
          (sb ht)).resolve_left fun e => by
            have := (fQ (hG ht)).2; rw [e, erase_eq_of_notMem us] at this; omega) h0
  · exact ji hf ht₀ hv s4 hn hN bN al hS
private noncomputable def jm {n : ℕ} {hn : 3 ≤ n} (S : a8 n hn) :
    a8 (n + 1) (by omega) := by
  set v := Fin.last n; set A := S.a.castSucc; set B := S.b.castSucc; set c' := S.c.castSucc
  have hab : A ≠ B := Fin.castSucc_inj.not.mpr S.hab
  have hac : A ≠ c' := Fin.castSucc_inj.not.mpr S.hac
  have hbc : B ≠ c' := Fin.castSucc_inj.not.mpr S.hbc
  have hav : A ≠ v := Fin.castSucc_ne_last _
  have hbv : B ≠ v := Fin.castSucc_ne_last _; have hcv : c' ≠ v := Fin.castSucc_ne_last _
  set T : Finset (Fin n) := {S.a, S.b, S.c}; set F : Finset (Fin (n + 1)) := {A, B, c', v}
  have hlt : ag T = {A, B, c'} := by simp [ag, T, A, B, c']
  set C := S.K.faces.map ag; have hnv : ∀ s ∈ C, v ∉ s := by simp [C, ag, v]
  have htp : ({A, B, c'} : Finset _) ∈ q3 3 C := hlt ▸ yk _ ▸ mem_map_of_mem _ S.ht₀
  obtain ⟨ham, hI, hT, hbf, hca⟩ := jl (jf S.amb) htp hnv
  let K' : FinSimplicialComplex (Fin (n + 1)) := ⟨C ∪ (F.powerset.erase ∅), ham.1.1, ham.1.2⟩
  have hbk : boundaryFacets 3 K' = _ := hbf; have hsk : F ∈ K'.faces := by simp [K', F]
  have hfo {p} (hp : p ∈ boundaryFacets 3 S.K) (ne : p ≠ T) : ag p ∈ boundaryFacets 3 K' :=
    by simp [hbk, mem_erase.mpr ⟨hlt ▸ ag.injective.ne ne, yk _ ▸ mem_map_of_mem _ hp⟩]
  let rt : Fin (n + 1) → Fin n := Fin.lastCases S.a id
  have hrF (s) : (ag s).image rt = s := by
    simp only [ag, Function.Embedding.coeFn_mk, map_eq_image, image_image]
    exact (image_congr fun i _ => Fin.lastCases_castSucc (motive := fun _ => Fin n) i).trans
      image_id
  let Kc := triangleCycleFaces (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩
  have hKc : triangleCycleFaces (⟨0, by omega⟩ : Fin (n + 1)) ⟨1, by omega⟩ ⟨2, by omega⟩ =
      Kc.map ag := by simp [Kc, triangleCycleFaces, ag]
  have hrs {q} (hq : q ⊆ F) : q.image rt ⊆ T := fun _ hi => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    rcases (by simpa [F] using hq hx : x = _ ∨ x = _ ∨ x = _ ∨ x = _) with
      rfl | rfl | rfl | rfl <;> simp [rt, v, A, B, c', T]
  have hrm {s} (hs : s ∈ K'.faces \ Kc.map ag) : s.image rt ∈ S.K.faces \ Kc := by
    obtain ⟨hS, hK⟩ := mem_sdiff.mp hs; rcases mem_union.mp hS with h | h
    · obtain ⟨r, hr, rfl⟩ := mem_map.mp h
      rw [hrF]; exact mem_sdiff.mpr ⟨hr, (hK <| mem_map_of_mem _ ·)⟩
    · have h1s := hrs (mem_powerset.mp (mem_erase.mp h).2)
      obtain ⟨i, hi⟩ := (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1).image rt
      have h3 : 3 ≤ i.1 := (by simp [T, S.ha3, S.hb3, S.hc3] : ∀ j ∈ T, 3 ≤ j.1) i (h1s hi)
      exact mem_sdiff.mpr ⟨S.K.down_closed T (fQ S.ht₀).1 _ h1s ⟨i, hi⟩,
        fun m => h3.not_gt ((by simp [Kc, triangleCycleFaces] : ∀ q ∈ Kc, ∀ j ∈ q, j.1 < 3)
          _ m i hi)⟩
  have hrb {s} (hs : s ∈ boundary 3 K' \ Kc.map ag) : s.image rt ∈ boundary 3 S.K \ Kc := by
    obtain ⟨h1s, hK⟩ := mem_sdiff.mp hs; obtain ⟨hS, t, ht, h2s⟩ := fQ h1s
    obtain ⟨h1, h2⟩ := mem_sdiff.mp (hrm (mem_sdiff.mpr ⟨hS, hK⟩))
    refine mem_sdiff.mpr ⟨gQ ⟨h1, ?_⟩, h2⟩
    rcases (by simpa only [hbk, mem_insert, mem_erase] using ht) with h | h | h | ⟨_, hm⟩
    on_goal 4 => obtain ⟨p, hp, rfl⟩ := mem_map.mp (yk _ ▸ hm)
                 exact ⟨p, hp, hrF p ▸ image_subset_image h2s⟩
    all_goals exact ⟨T, S.ht₀, (image_subset_image h2s).trans
      (hrs (by subst h; simp [F, insert_subset_iff]))⟩
  exact
    { K := K'
      pure3 := ⟨⟨F, hsk⟩, fun s ⟨hs, hM⟩ => (mem_union.mp hs).elim (fun h => by
          obtain ⟨r, hr, rfl⟩ := mem_map.mp h; obtain ⟨m, hm, h4, _⟩ := j7 S.pure3 hr
          simpa [ag, h4] using congrArg card
            (hM _ (mem_union_left _ (mem_map_of_mem _ hm)) (by simpa [ag])))
        fun h => by
          rw [hM F hsk (mem_powerset.mp (mem_erase.mp h).2), card_insert_of_notMem
            (by simp [hab, hac, hav]), card_insert_of_notMem (by simp [hbc, hbv]), card_pair hcv]⟩
      ballBd := by
        rw [hbk, yk]; exact eo (jg S.ballBd)
          (by simpa [ag] using fun _ h => (fQ h).2.1) hab hac hav hbc hbv hcv
          (hlt ▸ mem_map_of_mem _ S.ht₀) hI
      amb := ham
      noInt u _ := by
        obtain ⟨t, ht, hV⟩ : ∃ t ∈ boundaryFacets 3 K', u ∈ t :=
          if hU : u ∈ F then if hc : u = c' then ⟨{A, c', v}, by simp [hbk], by simp [hc]⟩
            else ⟨{A, B, v}, by simp [hbk], by simpa [F, hc] using hU⟩
          else Fin.lastCases (by simp [F, v]) (fun i hi => by
            obtain ⟨t, ht, h2i⟩ := (fQ (S.noInt i (by simp [S.vtx]))).2
            exact ⟨ag t, hfo ht fun e => hi (by
              rcases (by simpa [T, e] using h2i) with rfl | rfl | rfl <;> simp [F, A, B, c']),
              by simpa [ag] using h2i⟩) u hU
        exact gQ ⟨K'.down_closed t (fQ ht).1 _ (by simpa) (by simp),
          t, ht, by simpa⟩
      nfac := by
        change #(q0 K'.faces 4) = _
        rw [hT, card_insert_of_notMem (s := q0 C 4) fun h =>
          hnv _ (fQ h).1 (by simp)]
        have := S.nfac; simp [C, q0, filter_map, ag]; omega
      vtx := eq_univ_of_forall (Fin.lastCases (mem_biUnion.mpr ⟨F, hsk, by simp [F, v]⟩) fun i => by
        obtain ⟨s, hs, h1i⟩ := mem_biUnion.mp (by simp [S.vtx] : i ∈ vertices S.K)
        exact mem_biUnion.mpr ⟨_, mem_union_left _ (mem_map_of_mem _ hs), by simpa [ag] using h1i⟩)
      a := A, b := v, c := B, hab := hav, hac := hab, hbc := hbv.symm
      ha3 := S.ha3, hb3 := hn, hc3 := S.hb3, ht₀ := by
        rw [show ({A, v, B} : Finset _) = {A, B, v} by
          ext; simp only [mem_insert, mem_singleton, or_comm (b := _ = B)]]; simp [hbk]
      bd2 x hx y hy hxy := by
        have hm {t z} (hz : z ∈ ({A, v, B} : Finset _)) (hn : z ∉ t)
            (ht : t ∈ boundaryFacets 3 K') : t ∈ (boundaryFacets 3 K').erase {A, v, B} :=
          mem_erase.mpr ⟨(hn <| · ▸ hz), ht⟩
        have h3c : ({x, y} : Finset _) ⊆ {A, c', v} ∨ ({x, y} : Finset _) ⊆ {B, c', v} ∨
            ({x, y} : Finset _) ⊆ {A, B} := by
          rcases by simpa using hx with rfl | rfl | rfl <;>
            rcases by simpa using hy with rfl | rfl | rfl <;>
            first | exact (hxy rfl).elim | simp [insert_subset_iff]
        rcases h3c with h | h | h
        · exact ⟨_, hm (by simp) (by simp [hab.symm, hbc, hbv] : B ∉ _) (by simp [hbk]), h⟩
        · exact ⟨_, hm (by simp) (by simp [hab, hac, hav] : A ∉ _) (by simp [hbk]), h⟩
        · obtain ⟨p, hp, hAB⟩ := S.bd2 S.a (by simp) S.b (by simp) S.hab
          exact ⟨_, hm (by simp) (by simp [ag, v] : v ∉ _) (hfo (mem_of_mem_erase hp)
            (mem_erase.mp hp).1), h.trans (by simpa [ag, A, B] using
              (map_subset_map (f := Fin.castSuccEmb)).mpr hAB)⟩
      allCol := hca fun _ hσ => by
        obtain ⟨τ, hτ, rfl⟩ := mem_map.mp (yk _ ▸ hσ)
        rw [show q4 3 C = (q4 3 S.K.faces).map ag by
          unfold C q4; rw [yk, filter_map]; congr 1; ext; simp [ag], ← map_erase]
        have go {D} (h : CollapsesTo S.K.faces D) : CollapsesTo C (D.map ag) := by
          induction h with
          | refl => exact .refl
          | tail _ hs ih =>
            obtain ⟨p, hp, q, hq, _, _, hu, rfl⟩ := hs
            exact ih.tail ⟨_, mem_map_of_mem _ hp, _, mem_map_of_mem _ hq, by simpa [ag],
              by simpa [ag], fun _ hρ hs => by
                obtain ⟨r, hr, rfl⟩ := mem_map.mp hρ; exact congrArg ag
                  (hu r hr (by simpa [ag] using hs)), by simp [map_erase]⟩
        exact go (S.allCol τ hτ)
      ω σ τ := S.ω (σ.image rt) (τ.image rt)
      flat := by
        rw [hKc]; exact ⟨fun _ h => S.flat.1 _ (hrm h), fun _ a _ b _ c g r =>
          S.flat.2 _ (hrm a) _ (hrm b) _ (hrm c) (image_subset_image g) (image_subset_image r)⟩
      bdTriv := by
        obtain ⟨g, hg⟩ := S.bdTriv; rw [hKc]
        exact ⟨(g <| ·.image rt), fun _ a _ b h => hg _ (hrb a) _ (hrb b) (image_subset_image h)⟩
      notCyc := by
        rw [hKc]; rintro ⟨w, g, hg⟩; exact S.notCyc ⟨w, (g <| ag ·), fun _ a _ d h => by
          have hm {x} (m : x ∈ S.K.faces \ Kc) : ag x ∈ K'.faces \ Kc.map ag :=
            mem_sdiff.mpr ⟨mem_union_left _ (mem_map_of_mem _ (mem_sdiff.mp m).1),
              by simpa using (mem_sdiff.mp m).2⟩
          simpa only [hrF] using hg _ (hm a) _ (hm d) (by simpa [ag])⟩ }

/-- Every simplicial `1`-ball is shellable and constructible. -/
theorem constructible_of_simplicialBall_dim_one {V : Type*} [DecidableEq V]
    {K : FinSimplicialComplex V} (hball : IsSimplicialBall 1 K) :
    IsShellable 1 K ∧ IsConstructible 1 K := by
  obtain ⟨hpr, ⟨F⟩⟩ := hball
  let g (x : geomRealization K) : ℝ := (F x : ai 1) 0
  have hG : Continuous g :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp F.continuous)
  have hgi : Function.Injective g := fun _ _ h =>
    F.injective (xQ (PiLp.ext fun ⟨i, hi⟩ => by rcases i with _ | i; exacts [h, by omega]))
  have hM {z} (hz : z ∈ vertices K) : Pi.single z (1 : ℝ) ∈ geomRealization K :=
    let ⟨s, hs, hzs⟩ := mem_biUnion.mp hz
    ⟨fun w => by by_cases h : w = z <;> simp [h], {z},
      K.down_closed s hs {z} (singleton_subset_iff.mpr hzs) (by simp),
      fun _ => by simp [Pi.single_apply], by simp⟩
  let p (z : V) : ℝ := if hz : z ∈ vertices K then g ⟨Pi.single z 1, hM hz⟩ else 0
  have hI : Set.InjOn p (vertices K) := fun x hx y hy h => by_contra fun ne => by
    have hx' : x ∈ vertices K := hx; have hy' : y ∈ vertices K := hy
    simp only [p, hx', hy', ↓reduceDIte] at h
    simpa [Pi.single_eq_of_ne ne] using congrFun (congrArg Subtype.val (hgi h)) x
  have hsk {a b w : V} (hw : w ∈ vertices K) (he : ({a, b} : Finset V) ∈ K.faces)
      (hW : p a < p w) (hX : p w < p b) : False := by
    have hB : a ≠ b := by rintro rfl; linarith
    let seg (r : ℝ) : V → ℝ := (1 - r) • Pi.single a 1 + r • Pi.single b 1
    let cl (r : ℝ) := max 0 (min 1 r)
    let q (r : ℝ) : ℝ := g ⟨seg (cl r), ⟨fun _ => by
      have : 0 ≤ cl r ∧ cl r ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      simp only [seg, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> linarith, {a, b}, he, fun w hw => by
        by_contra hnw; simp only [mem_insert, mem_singleton, not_or] at hnw
        exact hw (by simp [seg, hnw.1, hnw.2]),
      by simp [seg, sum_pair hB, hB.symm]⟩⟩
    have hcl : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hqc : Continuous q := hG.comp ((((continuous_const.sub hcl).smul continuous_const).add
      (hcl.smul continuous_const)).subtype_mk _)
    have hV {z} (h : z ∈ ({a, b} : Finset V)) : z ∈ vertices K := mem_biUnion.mpr ⟨_, he, h⟩
    obtain ⟨r, hr, hQ⟩ := intermediate_value_Ioo zero_le_one hqc.continuousOn
      ⟨by simpa [q, p, seg, cl, hV (z := a) (by simp)] using hW,
       by simpa [q, p, seg, cl, hV (z := b) (by simp)] using hX⟩
    have := congrFun (congrArg Subtype.val (hgi (by simpa only [q, p, dif_pos hw] using hQ))) a
    simp [seg, cl, hB.symm, min_eq_right hr.2.le, max_eq_right hr.1.le,
      Pi.single_eq_of_ne (show a ≠ w by rintro rfl; linarith)] at this; linarith [hr.2]
  set P := (vertices K).image p; set m := #P; let ord : Fin m ≃o P := P.orderIsoOfFin rfl
  have h2m : 2 ≤ m := by
    obtain ⟨_, hs⟩ := hpr.1; obtain ⟨e, he, h2, _⟩ := j7 hpr hs
    exact (h2.symm.trans_le (card_le_card fun _ h => mem_biUnion.mpr ⟨e, he, h⟩)).trans_eq
      (card_image_of_injOn hI).symm
  choose u hU hP using fun k : ℕ => mem_image.mp (ord ⟨min k (m - 1), by omega⟩).2
  have hL {i j} (_ : i < j) (_ : j < m) : p (u i) < p (u j) :=
    hP i ▸ hP j ▸ ord.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hJ {i j} (_ : i < m) (_ : j < m) (h : u i = u j) : i = j := by
    by_contra; rcases lt_or_gt_of_ne ‹_› with g | g <;> [have := hL g ‹_›; have := hL g ‹_›] <;>
      simp_all
  have hed {e} (he : e ∈ K.faces) (h2e : #e = 2) : ∃ k, k + 1 < m ∧ e = {u k, u (k + 1)} := by
    have hsj {z} (hz : z ∈ vertices K) : ∃ i < m, u i = z :=
      let i := ord.symm ⟨p z, mem_image_of_mem p hz⟩
      ⟨i, i.2, hI (hU i) hz (by simp [hP, min_eq_left (by omega : i.1 ≤ m - 1), i])⟩
    obtain ⟨a, b, hB, rfl⟩ := card_eq_two.mp h2e
    obtain ⟨i, hi, rfl⟩ := hsj (mem_biUnion.mpr ⟨_, he, mem_insert_self a _⟩)
    obtain ⟨j, hj, rfl⟩ := hsj (mem_biUnion.mpr ⟨_, he, mem_insert_of_mem (mem_singleton_self b)⟩)
    have h1 {i j} (_ : i < j) (hj : j < m) (h : ({u i, u j} : Finset V) ∈ K.faces) : j = i + 1 :=
      by_contra fun _ => hsk (hU (i + 1)) h (hL (by omega) (by omega)) (hL (by omega) hj)
    rcases lt_or_gt_of_ne (fun e : i = j => hB (e ▸ rfl)) with h | h
    · exact ⟨i, by omega, by rw [h1 h hj he]⟩
    · exact ⟨j, by omega, by rw [pair_comm, h1 h hi (pair_comm (u i) (u j) ▸ he)]⟩
  have hC (k) (hk : k + 1 < m) : ({u k, u (k + 1)} : Finset V) ∈ K.faces := by_contra fun hn => by
    let L (x : geomRealization K) : ℝ := ∑ i ∈ range (k + 1), x.1 (u i)
    have := Subtype.preconnectedSpace (convex_closedBall (0 : ai 1) 1).isPreconnected
    have hcn : IsPreconnected (Set.range L) := F.symm.surjective.range_comp L ▸
      isPreconnected_range ((continuous_finsetSum _ fun i _ =>
        (continuous_apply (u i)).comp continuous_subtype_val).comp F.symm.continuous)
    obtain ⟨x, hx⟩ : (1 / 2 : ℝ) ∈ Set.range L := hcn.Icc_subset
      ⟨⟨_, hM (hU (k + 1))⟩, sum_eq_zero fun i hi => Pi.single_eq_of_ne (fun e => by
        have lt := mem_range.mp hi; have := hJ (by omega) hk e; omega) 1⟩
      ⟨⟨_, hM (hU k)⟩, (sum_eq_single_of_mem k (self_mem_range_succ k) fun i hi ne =>
        Pi.single_eq_of_ne (fun e => ne (hJ (by have := mem_range.mp hi; omega) (by omega) e))
          1).trans (Pi.single_eq_same _ _)⟩ (by norm_num)
    obtain ⟨_, s, hs, h0, hS⟩ := x.2; obtain ⟨e, he, h2e, hR⟩ := j7 hpr hs
    obtain ⟨j, hj, rfl⟩ := hed he h2e; dsimp only [L] at hx
    have hxz {i} (_ : i < k + 1) (g : i ≠ j ∧ i ≠ j + 1) : x.1 (u i) = 0 := by_contra fun nz =>
      (mem_insert.mp (hR (h0 _ nz))).elim (fun e => g.1 (hJ (by omega) (by omega) e)) fun e =>
        g.2 (hJ (by omega) hj (mem_singleton.mp e))
    rcases lt_or_gt_of_ne (show j ≠ k by rintro rfl; exact hn he) with h | h
    · rw [← sum_subset (s₁ := {j, j + 1}) (by intro; simp; omega) fun _ hi g =>
          hxz (mem_range.mp hi) (by simp at g; omega), sum_pair (by omega),
        ← sum_pair (f := x.1) fun e => absurd (hJ (by omega) hj e) (by omega),
        ← sum_subset hR fun _ _ => not_imp_comm.mp (h0 _), hS] at hx; linarith
    · rw [sum_eq_zero fun _ hi => hxz (mem_range.mp hi) (by have := mem_range.mp hi; omega)] at hx
      linarith
  let sg (i) := ({u i, u (i + 1)} : Finset V).powerset.erase ∅
  let pt (k) := (range (k + 1)).biUnion sg
  have hE : K.faces = pt (m - 2) := by
    ext s; simp only [pt, sg, mem_biUnion, mem_range, mem_erase, mem_powerset]
    exact ⟨fun hs => let ⟨_, he, h2, hr⟩ := j7 hpr hs; let ⟨i, _, ei⟩ := hed he h2
      ⟨i, by omega, (K.nonempty_of_mem s hs).ne_empty, ei ▸ hr⟩,
      fun ⟨i, _, ne, hr⟩ => K.down_closed _ (hC i (by omega)) s hr (nonempty_iff_ne_empty.mpr ne)⟩
  have hA (k) (hk : k + 1 < m) : IsShellableFaces 1 (pt k) ∧ IsConstructibleFaces 1 (pt k) := by
    induction k with
    | zero =>
      have h2c : #({u 0, u 1} : Finset V) = 2 :=
        card_pair fun e => absurd (hJ (by omega) hk e) (by omega)
      simpa [pt] using ⟨.simplex _ h2c, .simplex _ h2c⟩
    | succ k ih =>
      have h2c : #({u (k + 1), u (k + 2)} : Finset V) = 2 :=
        card_pair fun e => absurd (hJ (by omega) hk e) (by omega)
      have hi : pt k ∩ sg (k + 1) = ({u (k + 1)} : Finset V).powerset.erase ∅ := by
        ext s; simp only [pt, sg, mem_inter, mem_biUnion, mem_range, mem_erase, mem_powerset]
        refine ⟨fun ⟨⟨j, hj, _, g⟩, ne, r⟩ => ⟨ne, fun w hw => mem_singleton.mpr ?_⟩,
          fun ⟨ne, hs⟩ => ⟨⟨k, Nat.lt_succ_self k, ne, hs.trans (by simp)⟩, ne, hs.trans (by simp)⟩⟩
        rcases mem_insert.mp (r hw) with rfl | h2
        · rfl
        · rw [mem_singleton.mp h2] at hw
          rcases mem_insert.mp (g hw) with h1 | h1
          · exact absurd (hJ hk (by omega) h1) (by omega)
          · exact absurd (hJ hk (by omega) (mem_singleton.mp h1)) (by omega)
      rw [show pt (k + 1) = pt k ∪ sg (k + 1) by
        simp only [pt, range_add_one, biUnion_insert]; exact union_comm _ _]
      exact ⟨.add_succ _ (ih (by omega)).1 h2c (hi ▸ .simplex _ (by simp)),
        .union (ih (by omega)).2 (.simplex _ h2c) (hi ▸ .simplex _ (by simp))⟩
  exact show IsShellableFaces 1 _ ∧ IsConstructibleFaces 1 _ from hE ▸ hA (m - 2) (by omega)

/-- Combinatorial `2`-ball (pure `2`-pseudomanifold disk with connected vertex links). -/
def IsCombinatorialTwoBall {V : Type*} [DecidableEq V] (K : FinSimplicialComplex V) : Prop :=
  IsPure 2 K ∧
  (∀ e : Finset V, e.card = 2 → (K.faces.filter fun t => t.card = 3 ∧ e ⊆ t).card ≤ 2) ∧
  (∀ v : V, ({v} : Finset V) ∈ boundary 2 K →
    ((boundaryFacets 2 K).filter fun e => v ∈ e).card = 2) ∧
  (∀ e₁ ∈ boundaryFacets 2 K, ∀ e₂ ∈ boundaryFacets 2 K,
    Relation.ReflTransGen (fun p q => p ∈ boundaryFacets 2 K ∧ q ∈ boundaryFacets 2 K ∧
      (p ∩ q).Nonempty) e₁ e₂) ∧
  (∀ v ∈ vertices K, ∀ e₁ e₂ : Finset V, e₁.card = 2 → e₂.card = 2 → v ∉ e₁ → v ∉ e₂ →
    insert v e₁ ∈ K.faces → insert v e₂ ∈ K.faces →
    Relation.ReflTransGen (fun a b => a.card = 2 ∧ b.card = 2 ∧ v ∉ a ∧ v ∉ b ∧
      insert v a ∈ K.faces ∧ insert v b ∈ K.faces ∧ (a ∩ b).card = 1) e₁ e₂)
private def p4 {V} (C : Finset (Finset V)) : ℤ := ∑ s ∈ C, (-1 : ℤ) ^ (#s + 1)
private lemma jn {V} [DecidableEq V] {C D : Finset (Finset V)}
    (h : CollapsesTo C D) : p4 C = p4 D := by
  induction h with
  | refl => rfl
  | @tail X _ _ hs ih =>
    obtain ⟨σ, hσ, τ, hτ, hστ, hc, _, rfl⟩ := hs; let f (s : Finset V) := (-1 : ℤ) ^ (#s + 1)
    have := sum_erase_add X f hτ; have := sum_erase_add (X.erase τ) f (mem_erase.mpr ⟨hστ.ne, hσ⟩)
    have : f σ + f τ = 0 := by dsimp [f]; rw [hc, pow_succ]; ring
    exact ih.trans (by dsimp [p4, f] at *; linarith)
private lemma e8 {V} {C : Finset (Finset V)} (h : ∀ s ∈ C, #s ≤ 3)
    (hne : ∀ s ∈ C, s.Nonempty) :
    p4 C = #(q0 C 1) - #(q0 C 2) + #(q0 C 3) := by
  have hf : ∀ s ∈ C, (-1 : ℤ) ^ (#s + 1) = (if #s = 1 then 1 else 0) -
      (if #s = 2 then 1 else 0) + if #s = 3 then 1 else 0 := fun s hs => by
    have := h s hs; have := (hne s hs).card_pos
    rcases (by omega : #s = 1 ∨ #s = 2 ∨ #s = 3) with e | e | e <;> simp [e]
  simp [p4, sum_congr rfl hf, sum_add_distrib, sum_sub_distrib, q0]
private lemma b8 {V} [DecidableEq V] (A B : Finset (Finset V)) :
    ∑ a ∈ A, #({b ∈ B | b ⊆ a}) = ∑ b ∈ B, #({a ∈ A | b ⊆ a}) := by
  simp_rw [card_filter]; exact sum_comm
private lemma e9 {V} [DecidableEq V] {K : FinSimplicialComplex V}
    (hbd2 : ∀ v, ({v} : Finset V) ∈ boundary 2 K → #({e ∈ boundaryFacets 2 K | v ∈ e}) = 2) :
    #(boundaryFacets 2 K) = #(q0 (boundary 2 K) 1) := by
  have h := b8 (boundaryFacets 2 K) (q0 (boundary 2 K) 1)
  have h1 : ∀ e ∈ boundaryFacets 2 K, #({s ∈ q0 (boundary 2 K) 1 | s ⊆ e}) = 2 :=
    fun e he => by
      rw [show {s ∈ q0 (boundary 2 K) 1 | s ⊆ e} = e.powersetCard 1 by
      ext s; simp only [q0, boundary, mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun ⟨se, s1⟩ =>
        ⟨⟨⟨K.down_closed e (fQ he).1 s se (card_pos.mp (s1 ▸ Nat.one_pos)),
          e, he, se⟩, s1⟩, se⟩⟩, card_powersetCard, (fQ he).2.1]; rfl
  have h2 : ∀ s ∈ q0 (boundary 2 K) 1, #({e ∈ boundaryFacets 2 K | s ⊆ e}) = 2 :=
    fun s h => let ⟨v, e⟩ := card_eq_one.mp (fQ h).2
      by subst e; simpa using hbd2 v (fQ h).1
  rw [sum_const_nat h1, sum_const_nat h2] at h; omega
private lemma jo {α} {R : α → α → Prop} {x₀ c a b : α} (ha : a ≠ x₀) (hb : b ≠ x₀)
    (hs : ∀ ⦃p q⦄, R p q → R q p) (hl : ∀ p, R p x₀ → p ≠ x₀ → p = c) (h : ReflTransGen R a b) :
    ReflTransGen (fun p q => R p q ∧ p ≠ x₀ ∧ q ≠ x₀) a b := by
  let R' p q := R p q ∧ p ≠ x₀ ∧ q ≠ x₀
  suffices key : ∀ {y}, ReflTransGen R a y → (y ≠ x₀ ∧ ReflTransGen R' a y) ∨
      (y = x₀ ∧ ∃ p ≠ x₀, R p x₀ ∧ ReflTransGen R' a p) from
    (key h).elim And.right fun g => (hb g.1).elim
  intro _ hy; induction hy with
  | refl => exact .inl ⟨ha, .refl⟩
  | @tail u w _ huw ih =>
    by_cases hw : w = x₀
    · exact .inr ⟨hw, ih.elim (fun h => ⟨u, h.1, hw ▸ huw, h.2⟩) And.right⟩
    · exact .inl ⟨hw, ih.elim (fun h => h.2.tail ⟨huw, h.1, hw⟩)
        fun ⟨hu, p, hp, hpx, hap⟩ => ((hl p hpx hp).trans (hl w (hs (hu ▸ huw)) hw).symm) ▸ hap⟩
private lemma jr {V} [DecidableEq V] {K : FinSimplicialComplex V}
    (hK : IsCombinatorialTwoBall K) (ni : HasNoInteriorVertices 2 K) (hχ : p4 K.faces = 1)
    (gt : 1 < #(q0 K.faces 3)) :
    ∃ a b c : V, a ≠ c ∧ b ∉ ({a, c} : Finset V) ∧ insert b {a, c} ∈ q0 K.faces 3 ∧
      ({a, c} : Finset V) ∈ K.faces ∧ ({a, c} : Finset V) ∉ boundaryFacets 2 K ∧
      (∀ z ∈ ({a, c} : Finset V), ({b, z} : Finset V) ∈ boundaryFacets 2 K) ∧
      #({t ∈ q0 K.faces 3 | {a, c} ⊆ t}) = 2 := by
  set T := q0 K.faces 3; set B := boundaryFacets 2 K
  set E := q0 K.faces 2; set I := E \ B
  have tf (e) : {t ∈ T | e ⊆ t} = {t ∈ K.faces | #t = 3 ∧ e ⊆ t} := filter_filter _ _ _
  have bE : B ⊆ E := fun _ h => gQ ⟨(fQ h).1, (fQ h).2.1⟩
  have hBf : #B = #(q0 K.faces 1) := (e9 hK.2.2.1).trans <| congrArg card <| by
    ext s; simp only [q0, mem_filter, and_congr_left_iff]; intro h1
    obtain ⟨v, rfl⟩ := card_eq_one.mp h1
    exact ⟨fun h => (fQ h).1, fun h => ni v (mem_biUnion.mpr ⟨_, h, by simp⟩)⟩
  have hEul : (1 : ℤ) = #(q0 K.faces 1) - #E + #T := hχ.symm.trans (e8
    (fun _ hs => let ⟨_, _, h3, st⟩ := j7 hK.1 hs; (card_le_card st).trans h3.le)
    K.nonempty_of_mem)
  have hIB : #I + #B = #E := card_sdiff_add_card_eq_card bE
  have dI : ∀ e ∈ I, #({t ∈ T | e ⊆ t}) = 2 := fun e he => by
    obtain ⟨heE, heB⟩ := mem_sdiff.mp he; obtain ⟨eK, he2⟩ := fQ heE
    obtain ⟨t, htK, ht3, het⟩ := j7 hK.1 eK
    have hp : 0 < #({t ∈ T | e ⊆ t}) :=
      card_pos.mpr ⟨t, gQ ⟨gQ ⟨htK, ht3⟩, het⟩⟩
    have hu := tf e ▸ hK.2.1 e he2
    by_contra; exact heB (gQ ⟨eK, he2, tf e ▸ by omega⟩)
  obtain ⟨P, hTr, l1⟩ : ∃ P ∈ T, #({e ∈ I | e ⊆ P}) ≤ 1 := by_contra fun hn => by
    have h := sum_le_sum (s := T) (f := fun _ => 2) (g := fun t => #({e ∈ I | e ⊆ t}))
      fun t ht => by have : ¬ #({e ∈ I | e ⊆ t}) ≤ 1 := fun g => hn ⟨t, ht, g⟩; omega
    rw [sum_const, smul_eq_mul, b8, sum_const_nat dI] at h; omega
  obtain ⟨hKr, h3r⟩ := fQ hTr
  have mI {e} (hs : e ⊆ P) (h2 : #e = 2) (hn : e ∉ B) : e ∈ {r ∈ I | r ⊆ P} := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨gQ ⟨K.down_closed P hKr e hs (card_pos.mp (by omega)), h2⟩, hn⟩, hs⟩
  have h3T : #T * 3 = #I * 2 + #B * 1 := by
    have e3 : ∀ t ∈ T, #({e ∈ E | e ⊆ t}) = 3 := fun t ht => by
      rw [show {e ∈ E | e ⊆ t} = t.powersetCard 2 by
        ext e; simp only [E, q0, mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun ⟨et, h2⟩ =>
          ⟨⟨K.down_closed t (fQ ht).1 e et (card_pos.mp (by omega)), h2⟩, et⟩⟩,
        card_powersetCard, (fQ ht).2]; rfl
    have hl := b8 T E; rwa [sum_const_nat e3, ← sdiff_union_of_subset bE, sum_union
      sdiff_disjoint, sum_const_nat dI, sum_const_nat fun e h => tf e ▸ (fQ h).2.2] at hl
  obtain ⟨M, he₀⟩ : ∃ M, {e ∈ I | e ⊆ P} = {M} := card_eq_one.mp <| by_contra fun _ => by
    set U := P.powersetCard 2; have u3 : #U = 3 := by rw [card_powersetCard, h3r]; rfl
    have uB : U ⊆ B := fun _ h => let ⟨g, g2⟩ := mem_powersetCard.mp h
      by_contra fun n => by have := card_pos.mpr ⟨_, mI g g2 n⟩; omega
    obtain ⟨X, hX⟩ := card_pos.mp (by omega : 0 < #U)
    have : #B ≤ #U := card_le_card fun e he => by
      have hp := hK.2.2.2.1 X (uB hX) e he; clear he; induction hp with
      | refl => exact hX
      | tail _ hs ih =>
        obtain ⟨z, hz⟩ := hs.2.2; have zt := (mem_powersetCard.mp ih).1 (mem_inter.mp hz).1
        have h2 : #(P.erase z) = 2 := by rw [card_erase_of_mem zt, h3r]
        have ef := eq_of_subset_of_card_le (filter_subset_filter (z ∈ ·) uB) (by
          rw [hK.2.2.1 z (ni z (mem_biUnion.mpr ⟨P, hKr, zt⟩)), show {w ∈ U | z ∈ w} =
            U.erase (P.erase z) by
            ext w; simp only [U, mem_filter, mem_erase, mem_powersetCard]
            exact ⟨fun h => ⟨fun eq => notMem_erase z P (eq ▸ h.2), h.1⟩, fun ⟨ne, g, c2⟩ =>
              ⟨⟨g, c2⟩, by_contra fun n =>
                ne (eq_of_subset_of_card_le (subset_erase.mpr ⟨g, n⟩) (by omega))⟩⟩,
            card_erase_of_mem (mem_powersetCard.mpr ⟨erase_subset _ _, h2⟩), u3])
        exact (fQ (ef ▸ gQ ⟨hs.2.1, (mem_inter.mp hz).2⟩)).1
    omega
  have ⟨mI0, mt⟩ := fQ (he₀ ▸ mem_singleton_self M)
  have ⟨mE, mB⟩ := mem_sdiff.mp mI0
  obtain ⟨a, c, ac, rfl⟩ := card_eq_two.mp (fQ mE).2
  obtain ⟨b, bt, bn⟩ := not_subset.mp fun h : P ⊆ {a, c} =>
    absurd (card_le_card h) (by simp [h3r, ac])
  obtain rfl : insert b {a, c} = P := eq_of_subset_of_card_le (insert_subset bt mt)
    (by simp [h3r, bn, ac])
  refine ⟨a, b, c, ac, bn, hTr, (fQ mE).1, mB, fun z hz => by_contra fun hn => ?_,
    dI _ mI0⟩
  have hbz : b ≠ z := fun e => bn (e ▸ hz)
  have hm := mem_singleton.mp (he₀ ▸ mI (insert_subset_iff.mpr ⟨mem_insert_self _ _,
    singleton_subset_iff.mpr (mem_insert_of_mem hz)⟩) (card_pair hbz) hn)
  exact bn (hm ▸ mem_insert_self b _)
private lemma fd {V} [DecidableEq V]
    (K : FinSimplicialComplex V) (hK : IsCombinatorialTwoBall K)
    (ni : HasNoInteriorVertices 2 K) (hχ : p4 K.faces = 1) :
    IsShellable 2 K ∧ IsConstructible 2 K := by
  set T := q0 K.faces 3; set B := boundaryFacets 2 K
  by_cases gt : 1 < #T; swap
  · obtain ⟨W, hW⟩ := hK.1.1; obtain ⟨t, htK, ht3, _⟩ := j7 hK.1 hW
    have heq : K.faces = t.powerset.erase ∅ := by
      ext s; refine ⟨fun hs => let ⟨r, hr, h3, hsr⟩ := j7 hK.1 hs; mem_erase.mpr
        ⟨(K.nonempty_of_mem s hs).ne_empty, mem_powerset.mpr (card_le_one_iff.mp (by omega : #T ≤ 1)
          (gQ ⟨hr, h3⟩) (gQ ⟨htK, ht3⟩) ▸ hsr)⟩, fun h =>
        K.down_closed t htK s (mem_powerset.mp (mem_erase.mp h).2)
          (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)⟩
    exact show IsShellableFaces 2 _ ∧ IsConstructibleFaces 2 _ from
      heq ▸ ⟨.simplex t ht3, .simplex t ht3⟩
  have tf (e) : {t ∈ T | e ⊆ t} = {t ∈ K.faces | #t = 3 ∧ e ⊆ t} := filter_filter _ _ _
  obtain ⟨a, b, c, ac, bn, rT, aK, aB, bz, dg⟩ := jr hK ni hχ gt
  have ba : b ≠ a := by rintro rfl; exact bn (mem_insert_self _ _)
  have bc : b ≠ c := by rintro rfl; exact bn (mem_insert_of_mem (mem_singleton_self b))
  set R := insert b ({a, c} : Finset V); obtain ⟨rK, r3⟩ := fQ rT
  have m2 := card_pair ac
  have un {z t} (hz : z ∈ ({a, c} : Finset V)) (ht : t ∈ T) (hs : ({b, z} : Finset V) ⊆ t) :
      t = R := card_le_one_iff.mp (tf _ ▸ (fQ (bz z hz)).2.2.le)
    (gQ ⟨ht, hs⟩) (gQ ⟨rT, insert_subset_iff.mpr
      ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hz)⟩⟩)
  have bo {t} (ht : t ∈ T) (bt : b ∈ t) : t = R := by
    obtain ⟨htK, ht3⟩ := fQ ht
    have hp := hK.2.2.2.2 b (mem_biUnion.mpr ⟨t, htK, bt⟩) {a, c} (t.erase b) m2
      (by rw [card_erase_of_mem bt, ht3]) bn (notMem_erase b t) rK (by rwa [insert_erase bt])
    rw [← insert_erase bt]; congr 1; symm; generalize t.erase b = x at hp; induction hp with
    | refl => rfl
    | tail _ hs ih =>
      subst ih; obtain ⟨z, hz⟩ := card_eq_one.mp hs.2.2.2.2.2.2
      obtain ⟨z1, z2⟩ := mem_inter.mp (hz ▸ mem_singleton_self z)
      rw [← erase_insert hs.2.2.2.1, un z1 (gQ ⟨hs.2.2.2.2.2.1,
        by rw [card_insert_of_notMem hs.2.2.2.1, hs.2.1]⟩)
        (insert_subset_iff.mpr ⟨mem_insert_self _ _,
          singleton_subset_iff.mpr (mem_insert_of_mem z2)⟩), erase_insert bn]
  let K' : FinSimplicialComplex V := ⟨{s ∈ K.faces | b ∉ s},
    fun s h => K.nonempty_of_mem s (fQ h).1, fun s hs r hr ne =>
      gQ ⟨K.down_closed s (fQ hs).1 r hr ne, ((fQ hs).2 <| hr ·)⟩⟩
  obtain ⟨Q, qm, qr⟩ := exists_mem_ne (dg.symm ▸ Nat.one_lt_two) R
  have hRm : R ∈ {t ∈ T | {a, c} ⊆ t} := gQ ⟨rT, subset_insert b _⟩
  have p2 : {t ∈ T | {a, c} ⊆ t} = {R, Q} :=
    (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hRm, singleton_subset_iff.mpr qm⟩)
      (by rw [dg, card_pair qr.symm])).symm
  have hT' : q0 K'.faces 3 = T.erase R := by
    ext; simp only [q0, T, K', mem_erase, mem_filter]
    exact ⟨fun h => ⟨(h.1.2 <| · ▸ mem_insert_self _ _), h.1.1, h.2⟩,
      fun h => ⟨⟨h.2.1, (h.1 <| bo (gQ h.2) ·)⟩, h.2.2⟩⟩
  have sp : K.faces = K'.faces ∪ (R.powerset.erase ∅) := by
    ext s; simp only [K', mem_union, mem_filter, mem_erase, mem_powerset]
    exact ⟨fun hs => if hb' : b ∈ s then let ⟨_, ht, h3, st⟩ := j7 hK.1 hs
        .inr ⟨(K.nonempty_of_mem s hs).ne_empty, bo (gQ ⟨ht, h3⟩) (st hb') ▸ st⟩
        else .inl ⟨hs, hb'⟩,
      fun h => h.elim And.left fun ⟨ne, sR⟩ =>
        K.down_closed R rK s sR (nonempty_iff_ne_empty.mpr ne)⟩
  have subAC {s : Finset V} (sR : s ⊆ R) (bs : b ∉ s) : s ⊆ {a, c} :=
    fun x hx => (mem_insert.mp (sR hx)).resolve_left fun e => bs (e ▸ hx)
  have hB' : boundaryFacets 2 K' = insert {a, c} ((B.erase {a, b}).erase {b, c}) := by
    have hf (e) : {t ∈ K'.faces | #t = 3 ∧ e ⊆ t} = {t ∈ T | e ⊆ t}.erase R := by
      ext t; have := Finset.ext_iff.mp hT' t
      simp only [T, K', q0, mem_erase, mem_filter] at this ⊢
      exact ⟨fun ⟨a, b, c⟩ => ⟨(this.mp ⟨a, b⟩).1, (this.mp ⟨a, b⟩).2, c⟩,
        fun ⟨a, b, c⟩ => ⟨(this.mpr ⟨a, b⟩).1, b.2, c⟩⟩
    ext e; simp only [boundaryFacets, B, mem_insert, mem_erase, mem_filter, hf, ← tf]
    simp only [K', mem_filter]; rcases eq_or_ne e {a, c} with rfl | nc
    · simp [aK, bn, m2, p2, qr.symm]
    · have nt (h2 : #e = 2) (be : b ∉ e) : R ∉ {t ∈ T | e ⊆ t} := fun h =>
        nc (eq_of_subset_of_card_le (subAC (fQ h).2 be) (by omega))
      simp only [nc, false_or]; refine ⟨fun ⟨⟨eK, be⟩, h2, h1⟩ =>
        ⟨fun e => be (e ▸ by simp), fun e => be (e ▸ by simp), eK, h2,
          by rwa [erase_eq_of_notMem (nt h2 be)] at h1⟩, fun ⟨nbc, nab, eK, h2, h1⟩ => ?_⟩
      have be : b ∉ e := fun hb => by
        obtain ⟨t, ht⟩ := card_eq_one.mp h1
        obtain ⟨tT, et⟩ := fQ (ht ▸ mem_singleton_self t)
        have eR : e ⊆ R := bo tT (et hb) ▸ et
        obtain ⟨w, hw⟩ := card_eq_one.mp (by rw [card_erase_of_mem hb, h2] : #(e.erase b) = 1)
        have we : e = {b, w} := by rw [← insert_erase hb, hw]
        have wac := subAC ((erase_subset b e).trans eR) (notMem_erase b e)
          (hw ▸ mem_singleton_self w)
        rcases mem_insert.mp wac with rfl | hwc
        · exact nab (we.trans (pair_comm b w))
        · exact nbc (mem_singleton.mp hwc ▸ we)
      exact ⟨⟨eK, be⟩, h2, by rwa [erase_eq_of_notMem (nt h2 be)]⟩
  have qK : Q ∈ K'.faces := (fQ (hT' ▸ mem_erase.mpr ⟨qr, (fQ qm).1⟩)).1
  have hJ : K'.faces ∩ (R.powerset.erase ∅) = ({a, c} : Finset V).powerset.erase ∅ := by
    ext s; simp only [K', mem_inter, mem_filter, mem_erase, mem_powerset]
    exact ⟨fun ⟨⟨_, bs⟩, ne, sR⟩ => ⟨ne, subAC sR bs⟩, fun ⟨ne, sac⟩ =>
      ⟨⟨K.down_closed _ aK s sac (nonempty_iff_ne_empty.mpr ne), fun h => bn (sac h)⟩,
        ne, sac.trans (subset_insert b _)⟩⟩
  have x1 : p4 K'.faces = 1 := by
    have h := sum_filter_add_sum_filter_not K.faces (b ∉ ·) fun s => (-1 : ℤ) ^ (#s + 1)
    rw [show {s ∈ K.faces | ¬b ∉ s} = ({a, c} : Finset V).powerset.image (insert b) by
        ext s; rw [mem_filter, sp]
        simp only [K', mem_union, mem_filter, mem_erase, mem_powerset, not_not, mem_image]
        refine ⟨fun ⟨hs, bs⟩ => ⟨s.erase b, subAC ((erase_subset b s).trans
          (hs.resolve_left fun g => g.2 bs).2) (notMem_erase b s), insert_erase bs⟩, ?_⟩
        rintro ⟨u, hu, rfl⟩
        exact ⟨.inr ⟨insert_ne_empty b u, insert_subset_insert b hu⟩, mem_insert_self b u⟩,
      sum_image fun x hx y hy e => by
        rw [← erase_insert (bn <| mem_powerset.mp hx ·), e,
          erase_insert (bn <| mem_powerset.mp hy ·)],
      show ∑ x ∈ ({a, c} : Finset V).powerset, (-1 : ℤ) ^ (#(insert b x) + 1) = ∑ x ∈ _, (-1) ^ #x
        from sum_congr rfl fun x hx => by
          rw [card_insert_of_notMem (bn <| mem_powerset.mp hx ·)]; ring,
      sum_powerset_neg_one_pow_card, if_neg (by simp), add_zero] at h; exact h.trans hχ
  have : #(q0 K'.faces 3) < #T := hT' ▸ card_erase_lt_of_mem rT
  suffices g : IsCombinatorialTwoBall K' ∧ HasNoInteriorVertices 2 K' from
    let ⟨h1, h2⟩ := fd K' g.1 g.2 x1
    show IsShellableFaces 2 _ ∧ IsConstructibleFaces 2 _ from sp ▸
      ⟨.add_succ R h1 r3 (hJ ▸ .simplex _ m2), .union h2 (.simplex R r3) (hJ ▸ .simplex _ m2)⟩
  have habB : ({a, b} : Finset V) ∈ B := pair_comm b a ▸ bz a (by simp)
  have hbcB : ({b, c} : Finset V) ∈ B := bz c (by simp)
  have nab_bc : ({a, b} : Finset V) ≠ {b, c} := fun e =>
    ac ((by simpa [ba.symm] using (e ▸ mem_insert_self a {b} : a ∈ ({b, c} : Finset V))))
  refine ⟨⟨⟨⟨Q, qK⟩, fun s ⟨hs, mx⟩ => ?_⟩,
    fun e => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ∘ hK.2.1 e,
    fun v hv => ?_, fun X hX Y hY => ?_, fun v hv X Y h1 h2 hv1 hv2 hi1 hi2 => ?_⟩, fun v hv => ?_⟩
  · obtain ⟨sK, bs⟩ := fQ hs; obtain ⟨t, ht, h3, st⟩ := j7 hK.1 sK
    rcases eq_or_ne t R with rfl | he
    · rw [mx Q qK ((subAC st bs).trans (fQ qm).2),
        (fQ (fQ qm).1).2]
    · rw [mx t (fQ (hT' ▸ mem_erase.mpr ⟨he, gQ ⟨ht, h3⟩⟩)).1 st, h3]
  · obtain ⟨vK, bv⟩ := fQ (fQ hv).1
    have vb : v ≠ b := fun e => bv (e ▸ mem_singleton_self v)
    have v2 := hK.2.2.1 v (ni v (mem_biUnion.mpr ⟨{v}, vK, by simp⟩))
    rw [hB', filter_insert]; split_ifs with vc
    · rw [card_insert_of_notMem fun h =>
          aB (mem_of_mem_erase (mem_of_mem_erase (fQ h).1)),
        show {e ∈ (B.erase {a, b}).erase {b, c} | v ∈ e} = {e ∈ B | v ∈ e}.erase {b, v} by
          ext e; simp only [mem_filter, mem_erase]
          rcases mem_insert.mp vc with rfl | hvc
          · exact ⟨fun ⟨⟨_, nab, eB⟩, ve⟩ => ⟨fun q => nab (q.trans (pair_comm b v)), eB, ve⟩,
              fun ⟨nbv, eB, ve⟩ => ⟨⟨fun q => ac (mem_singleton.mp
                ((mem_insert.mp (q ▸ ve)).resolve_left vb)),
                fun q => nbv (q.trans (pair_comm v b)), eB⟩, ve⟩⟩
          · obtain rfl := mem_singleton.mp hvc
            exact ⟨fun ⟨⟨nbc, _, eB⟩, ve⟩ => ⟨nbc, eB, ve⟩, fun ⟨nbc, eB, ve⟩ =>
              ⟨⟨nbc, fun q => (mem_insert.mp (q ▸ ve)).elim ac.symm (vb ∘ mem_singleton.mp),
                eB⟩, ve⟩⟩,
        card_erase_of_mem (gQ ⟨bz v vc, by simp⟩), v2]
    · have nva : v ≠ a ∧ v ≠ c := by simpa [not_or] using vc
      rwa [filter_erase, filter_erase, erase_eq_of_notMem fun h => by simp [vb, nva.2] at h,
        erase_eq_of_notMem fun h => by simp [vb, nva.1] at h]
  · have h2 : {r ∈ B | b ∈ r} = {{a, b}, {b, c}} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, habB, hbcB])
      (by rw [hK.2.2.1 b (ni b (mem_biUnion.mpr ⟨_, rK, by simp [R]⟩)), card_pair nab_bc])).symm
    let pr (x : Finset V) := if x = {a, b} ∨ x = {b, c} then {a, c} else x
    let rp (x : Finset V) := if x = {a, c} then {a, b} else x
    have hr {x} (h : x ∈ boundaryFacets 2 K') : rp x ∈ B ∧ pr (rp x) = x := by
      rcases mem_insert.mp (hB' ▸ h) with rfl | hx
      · simp [rp, pr, habB]
      · obtain ⟨nbc, nab, xB⟩ := by simpa only [mem_erase] using hx
        have nac : x ≠ {a, c} := fun e => aB (e ▸ xB)
        simp [rp, pr, nac, nab, nbc, xB]
    have hp := hK.2.2.2.1 _ (hr hX).1 _ (hr hY).1; rw [← (hr hX).2, ← (hr hY).2]
    generalize rp Y = y at hp ⊢; induction hp with
    | refl => exact .refl
    | @tail p q _ hs ih =>
      refine if hq : pr p = pr q then hq ▸ ih else ?_
      obtain ⟨z, hz⟩ := hs.2.2; obtain ⟨zp, zq⟩ := mem_inter.mp hz
      have mb {x} (h : x ∈ B) (g : b ∈ x) : pr x = {a, c} :=
        if_pos (by simpa using (h2 ▸ gQ ⟨h, g⟩ : x ∈ ({{a, b}, {b, c}} : Finset _)))
      have : z ≠ b := by rintro rfl; exact hq ((mb hs.1 zp).trans (mb hs.2.1 zq).symm)
      have mp {x} (g : z ∈ x) : z ∈ pr x := by
        dsimp only [pr]; split_ifs with h; exacts [by rcases h with rfl | rfl <;> simp_all, g]
      have pb {x} (g : x ∈ B) : pr x ∈ boundaryFacets 2 K' := by
        rw [hB']; dsimp only [pr]; split_ifs with h
        exacts [mem_insert_self _ _, by simp [g, (not_or.mp h).1, (not_or.mp h).2]]
      exact ih.tail ⟨pb hs.1, pb hs.2.1, z, mem_inter.mpr ⟨mp zp, mp zq⟩⟩
  · obtain ⟨W, hW, vW⟩ := mem_biUnion.mp hv
    have vb : v ≠ b := fun e => (fQ hW).2 (e ▸ vW)
    have hm {r} (hr : #r = 2) (vr : v ∉ r) (kR : insert v r ∈ K.faces) (n0 : r ≠ R.erase v) :
        insert v r ∈ K'.faces := gQ ⟨kR, fun hb' => n0 (by
      rw [← bo (gQ ⟨kR, by rw [card_insert_of_notMem vr, hr]⟩) hb', erase_insert vr])⟩
    have bRv : b ∈ R.erase v := mem_erase.mpr ⟨vb.symm, mem_insert_self b _⟩
    have hp := jo (x₀ := R.erase v) (c := Q.erase v)
      (fun e => (fQ hi1).2 (mem_insert_of_mem (by rwa [e])))
      (fun e => (fQ hi2).2 (mem_insert_of_mem (by rwa [e])))
      (fun p q h => ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1,
        inter_comm p q ▸ h.2.2.2.2.2.2⟩)
      (fun r ⟨g1, g2, g3, _, g5, _, g7⟩ n0 => ?_) (hK.2.2.2.2 v
        (mem_biUnion.mpr ⟨W, (fQ hW).1, vW⟩) X Y h1 h2 hv1 hv2
        (fQ hi1).1 (fQ hi2).1)
    swap
    · exact Relation.ReflTransGen.head_induction_on hp .refl fun h _ ih => ih.head
        ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, hm h.1.1 h.1.2.2.1 h.1.2.2.2.2.1 h.2.1,
          hm h.1.2.1 h.1.2.2.2.1 h.1.2.2.2.2.2.1 h.2.2, h.1.2.2.2.2.2.2⟩
    obtain ⟨z, hz⟩ := card_eq_one.mp g7
    obtain ⟨zr, zRv⟩ := mem_inter.mp (hz ▸ mem_singleton_self z)
    obtain ⟨zv, zR⟩ := mem_erase.mp zRv
    have va : v ∈ ({a, c} : Finset V) := (mem_insert.mp (by_contra fun hn => by
      rw [erase_eq_of_notMem hn, r3] at g2; omega)).resolve_left vb
    have tR : insert v r ∈ T := gQ ⟨g5, by rw [card_insert_of_notMem g3, g1]⟩
    have zb : z ≠ b := fun e => n0 (by
      rw [← un va tR (insert_subset_iff.mpr ⟨mem_insert_of_mem (e ▸ zr),
        singleton_subset_iff.mpr (mem_insert_self v r)⟩), erase_insert g3])
    have eac : ({a, c} : Finset V) = {v, z} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨va, singleton_subset_iff.mpr ((mem_insert.mp zR).resolve_left zb)⟩)
      (by rw [m2, card_pair zv.symm])).symm
    have hRQ : insert v r ∈ ({R, Q} : Finset _) := p2 ▸ gQ ⟨tR, eac ▸
      insert_subset_iff.mpr ⟨mem_insert_self v r, singleton_subset_iff.mpr (mem_insert_of_mem zr)⟩⟩
    rcases by simpa using hRQ with hR0 | hQ0
    · exact (n0 (by rw [← hR0, erase_insert g3])).elim
    · rw [← hQ0, erase_insert g3]
  · obtain ⟨s, hs, vs⟩ := mem_biUnion.mp hv; obtain ⟨sK, bs⟩ := fQ hs
    have vb : v ≠ b := fun e => bs (e ▸ vs)
    obtain ⟨vK, e, eB, ve⟩ := fQ (ni v (mem_biUnion.mpr ⟨s, sK, vs⟩))
    refine gQ ⟨gQ ⟨vK, by simp [vb.symm]⟩,
      if e = {a, b} ∨ e = {b, c} then {a, c} else e, ?_, ?_⟩
    · rw [hB']; split_ifs with h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mpr
          ⟨(not_or.mp h).2, mem_erase.mpr ⟨(not_or.mp h).1, eB⟩⟩)
    · split_ifs with h
      · rcases h with rfl | rfl <;>
          simp [by simpa [vb] using singleton_subset_iff.mp ve]
      · exact ve
termination_by #(q0 K.faces 3)

/-- Every locally constructible `2`-ball without interior vertices is shellable and
constructible. -/
theorem constructible_of_lc_two_ball_no_interior_vertices {V : Type*} [DecidableEq V]
    {K : FinSimplicialComplex V} (hball : IsCombinatorialTwoBall K)
    (hnoInt : HasNoInteriorVertices 2 K)
    (hcol : ∃ σ ∈ boundaryFacets 2 K, CollapsesTo K.faces ((boundary 2 K).erase σ)) :
    IsShellable 2 K ∧ IsConstructible 2 K := by
  obtain ⟨e, hs, hc⟩ := hcol
  refine fd K hball hnoInt ((jn hc).trans ?_)
  have hle : ∀ s ∈ boundary 2 K, #s ≤ 2 := fun s h =>
    let ⟨_, _, he, r⟩ := fQ h; (card_le_card r).trans (fQ he).2.1.le
  have hbd := e8 (C := boundary 2 K) (fun s h => (hle s h).trans (by omega))
    fun s h => K.nonempty_of_mem s (fQ h).1
  rw [show q0 (boundary 2 K) 2 = boundaryFacets 2 K by
      ext s; simp only [q0, boundary, mem_filter]
      exact ⟨fun ⟨⟨_, q, hq, sq⟩, s2⟩ =>
          eq_of_subset_of_card_le sq ((fQ hq).2.1.trans s2.symm).le ▸ hq,
        fun h => ⟨⟨(fQ h).1, s, h, Subset.rfl⟩, (fQ h).2.1⟩⟩,
    show q0 (boundary 2 K) 3 = ∅ from
      filter_eq_empty_iff.mpr fun s h s3 => absurd (hle s h) (by omega), card_empty,
    e9 hball.2.2.1] at hbd
  have := sum_erase_add (boundary 2 K) (fun s => (-1 : ℤ) ^ (#s + 1))
    (gQ ⟨(fQ hs).1, e, hs, Subset.rfl⟩)
  rw [(fQ hs).2.1] at this; norm_num at this; dsimp [p4] at hbd ⊢; linarith

end StackAndLowDim

open Classical in
/-- The `48` tetrahedral facets of the shellable `16`-vertex parent `3`-ball `parentBall16`. -/
noncomputable def parentFacets16 : Finset (Finset (Fin 16)) :=
  (([(0,3,4,10),(0,3,4,12),(0,4,5,12),(0,5,6,12),(0,6,7,12),(0,7,8,12),(0,8,9,12),(0,2,7,8),
  (0,2,6,7),(0,2,6,8),(0,5,6,8),(0,5,8,9),(0,4,5,9),(0,4,9,10),(0,9,10,12),(0,10,11,12),(1,3,4,12),
  (1,4,5,12),(1,5,6,12),(1,6,7,12),(1,7,8,12),(1,8,9,12),(1,9,10,12),(1,10,11,12),(1,3,4,15),
  (1,4,5,15),(1,3,12,15),(1,11,12,15),(1,5,11,15),(1,5,6,11),(1,6,10,11),(1,6,9,10),(1,6,7,9),
  (2,6,7,9),(2,6,9,10),(2,4,9,10),(2,3,4,10),(5,8,9,13),(5,6,8,13),(5,6,11,13),(1,8,9,13),
  (6,10,11,13),(0,10,11,13),(5,9,13,14),(5,11,13,14),(0,11,13,14),(1,9,13,14),(0,1,13,14)] :
    List (Fin 16 × Fin 16 × Fin 16 × Fin 16)).map fun q => {q.1, q.2.1, q.2.2.1, q.2.2.2}).toFinset

open Classical in
/-- The `48` tetrahedral facets of the `15`-vertex counterexample `3`-ball `counterexampleBall15`.
-/
noncomputable def counterexampleFacets15 : Finset (Finset (Fin 15)) :=
  (([(0,3,4,10),(0,3,4,12),(0,4,5,12),(0,5,6,12),(0,6,7,12),(0,7,8,12),(0,8,9,12),(0,2,7,8),
  (0,2,6,7),(0,2,6,8),(0,5,6,8),(0,5,8,9),(0,4,5,9),(0,4,9,10),(0,9,10,12),(0,10,11,12),(1,3,4,12),
  (1,4,5,12),(1,5,6,12),(1,6,7,12),(1,7,8,12),(1,8,9,12),(1,9,10,12),(1,10,11,12),(1,2,3,4),
  (1,2,4,5),(1,2,3,12),(1,2,11,12),(1,2,5,11),(1,5,6,11),(1,6,10,11),(1,6,9,10),(1,6,7,9),(2,6,7,9),
  (2,6,9,10),(2,4,9,10),(2,3,4,10),(5,8,9,13),(5,6,8,13),(5,6,11,13),(1,8,9,13),(6,10,11,13),
  (0,10,11,13),(5,9,13,14),(5,11,13,14),(0,11,13,14),(1,9,13,14),(0,1,13,14)] :
    List (Fin 15 × Fin 15 × Fin 15 × Fin 15)).map fun q => {q.1, q.2.1, q.2.2.1, q.2.2.2}).toFinset

/-- The shellable `16`-vertex, `48`-tetrahedron parent `3`-ball (`f = (16, 77, 110, 48)`). -/
noncomputable def parentBall16 : FinSimplicialComplex (Fin 16) :=
  { faces := parentFacets16.biUnion fun t => t.powerset.erase ∅
    nonempty_of_mem := fun _ hs => Finset.nonempty_iff_ne_empty.mpr
      (Finset.mem_erase.mp (Finset.mem_biUnion.mp hs).choose_spec.2).1
    down_closed := fun _ hs _ hrs hr => let ⟨t, ht, h⟩ := Finset.mem_biUnion.mp hs
      Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_erase.mpr ⟨hr.ne_empty,
        Finset.mem_powerset.mpr (hrs.trans (Finset.mem_powerset.mp (Finset.mem_erase.mp h).2))⟩⟩ }

/-- The `15`-vertex, `48`-tetrahedron counterexample `3`-ball (`15 ↦ 2` quotient). -/
noncomputable def counterexampleBall15 : FinSimplicialComplex (Fin 15) :=
  { faces := counterexampleFacets15.biUnion fun t => t.powerset.erase ∅
    nonempty_of_mem := fun _ hs => Finset.nonempty_iff_ne_empty.mpr
      (Finset.mem_erase.mp (Finset.mem_biUnion.mp hs).choose_spec.2).1
    down_closed := fun _ hs _ hrs hr => let ⟨t, ht, h⟩ := Finset.mem_biUnion.mp hs
      Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_erase.mpr ⟨hr.ne_empty,
        Finset.mem_powerset.mpr (hrs.trans (Finset.mem_powerset.mp (Finset.mem_erase.mp h).2))⟩⟩ }

/-- Type-(ii) vertex quotient `Fin 16 → Fin 15` sending `15 ↦ 2` and fixing `0, …, 14`. -/
def typeIIQuot (i : Fin 16) : Fin 15 := if h : i.1 < 15 then ⟨i.1, h⟩ else 2

/-- Edge `S₃`-cocycle on `counterexampleBall15[{3, …, 14}]` for `{0, 1, 2}`. -/
def foxEdgePerm (u v : Fin 15) : Equiv.Perm (Fin 3) :=
  let raw (a b : ℕ) : Equiv.Perm (Fin 3) :=
    if (a, b) = (9, 12) then Equiv.swap 0 1 * Equiv.swap 1 2
    else if (a, b) = (6, 12) then Equiv.swap 1 2 * Equiv.swap 0 1
    else if (a, b) = (7, 12) ∨ (a, b) = (8, 12) then Equiv.swap 0 1
    else if (a, b) ∈ ([(3, 4), (4, 10), (4, 12), (5, 12), (6, 7), (6, 9), (9, 10)] :
        List (ℕ × ℕ)) then Equiv.swap 1 2
    else if (a, b) ∈ ([(5, 6), (5, 8), (5, 13), (6, 11), (8, 9), (9, 13), (10, 11),
        (10, 12), (11, 13), (13, 14)] : List (ℕ × ℕ)) then Equiv.swap 0 2
    else 1
  if u.1 ≤ v.1 then raw u.1 v.1 else (raw v.1 u.1)⁻¹

/-- Minimum vertex in `{3, …, 14}` of a face outside `triangleCycleFaces 0 1 2`. -/
def foxAnchor (σ : Finset (Fin 15)) : Fin 15 := ((σ.filter fun i : Fin 15 => 3 ≤ i.1).min).getD 3

/-- Flat `S₃`-connection on `counterexampleBall15.faces \ triangleCycleFaces 0 1 2`. -/
def foxConnection (σ τ : Finset (Fin 15)) : Equiv.Perm (Fin 3) :=
  foxEdgePerm (foxAnchor σ) (foxAnchor τ)

section ConcreteCerts
open Finset
private def q8 (n m : ℕ) : Finset (Fin n) := univ.filter fun i => m.testBit i.1
private def x9 (n m : ℕ) : List (Fin n) := (List.finRange n).filter fun i => m.testBit i.1
private def q2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | k + 1, m => Nat.add (Nat.mod m 2) (q2 k (Nat.div m 2))
private def q5 (a b : ℕ) : Bool := Nat.beq (Nat.land a b) a
private lemma q5e {a b : ℕ} : q5 a b = true ↔ a &&& b = a := Iff.of_eq Nat.beq_eq
private lemma nQ (x y : ℕ) : Nat.beq x y = (x == y) := by
  cases h : x.beq y
  · exact (beq_eq_false_iff_ne.mpr fun e => by subst e; simp [Nat.beq_refl] at h).symm
  · exact (beq_iff_eq.mpr (Nat.eq_of_beq_eq_true h)).symm
private def m1 (a : ℕ) : ℕ := 1 <<< a
private def m2 (a b : ℕ) : ℕ := m1 a ||| m1 b
private def m3 (a b c : ℕ) : ℕ := m2 a b ||| m1 c
private def m4 (a b c d : ℕ) : ℕ := m3 a b c ||| m1 d
private def q1 (n : ℕ) (ms : List ℕ) : Finset (Finset (Fin n)) := (ms.map (q8 n)).toFinset
private lemma z4 {n : ℕ} {ms : List ℕ} {s : Finset (Fin n)} :
    s ∈ q1 n ms ↔ ∃ m ∈ ms, q8 n m = s := by
  rw [q1, List.mem_toFinset, List.mem_map]
private lemma k5 {n m : ℕ} {i : Fin n} : i ∈ q8 n m ↔ m.testBit i.1 = true := by
  simp [q8]
private lemma u7 {n m : ℕ} {i : Fin n} : i ∈ x9 n m ↔ i ∈ q8 n m := by
  simp [x9, q8]
private lemma gq {n k a : ℕ} (ha : a < 2 ^ n) (hk : ¬ k < n) : a.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
private lemma k6 {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : q8 n a = q8 n b) : a = b :=
  Nat.eq_of_testBit_eq fun k => if hk : k < n then by
    simpa [k5] using Finset.ext_iff.mp h ⟨k, hk⟩
  else by rw [gq ha hk, gq hb hk]
private lemma n4 {n : ℕ} (l : List ℕ) (x : ℕ) (hl : l.Nodup)
    (hlt : ∀ y ∈ l, y < 2 ^ n) (hx : x < 2 ^ n) :
    (q1 n l).erase (q8 n x) = q1 n (l.erase x) := by
  ext s; simp only [z4, mem_erase]
  refine ⟨fun ⟨hn, y, hy, e⟩ => ⟨y, (List.mem_erase_of_ne fun q => hn (by rw [← e, q])).mpr hy, e⟩,
    fun ⟨y, hy, e⟩ => ⟨fun q => ?_, y, eQ hy, e⟩⟩
  subst e; obtain rfl := k6 (hlt y (eQ hy)) hx q
  have := List.nodup_iff_count_le_one.mp hl y; have := List.count_erase_self (a := y) (l := l)
  have := List.count_pos_iff.mpr hy; omega
private lemma kq {n a b : ℕ} (hb : b < 2 ^ n) (h : q5 a b = true) : a < 2 ^ n := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact Nat.two_pow_pos n
  · by_contra hge
    have hle : n ≤ a.log2 := (Nat.le_log2 ha0).mpr (Nat.not_lt.mp hge)
    have h0 := congrArg (·.testBit a.log2) (q5e.mp h)
    rw [Nat.testBit_log2 ha0, Nat.testBit_and, gq hb (by omega), Bool.and_false] at h0
    exact Bool.false_ne_true h0
private lemma u5 {n a b : ℕ} (ha : a < 2 ^ n) :
    q5 a b = true ↔ q8 n a ⊆ q8 n b := by
  simp only [q5e, subset_iff, k5, Fin.forall_iff]
  refine ⟨fun h i lt hi => by simpa [hi] using congrArg (·.testBit i) h,
    fun h => Nat.eq_of_testBit_eq fun k => ?_⟩
  by_cases hk : k < n
  · cases h1 : a.testBit k
    · simp [h1]
    · simp [h1, h k hk h1]
  · simp [gq ha hk]
private lemma x5 (n m : ℕ) : (q8 n m).card = q2 n m := by
  have he : q8 n m = (x9 n m).toFinset := by ext i; simp [x9, q8]
  have hr : ∀ k, List.range k = (List.finRange k).map Fin.val := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ_eq_map, List.finRange_succ, List.map_cons, ih, List.map_map,
        List.map_map]; rfl
  have hp : ∀ k m, ((List.range k).filter m.testBit).length = q2 k m := fun k => by
    induction k with
    | zero => simp [q2]
    | succ k ih =>
      intro m; cases m with
      | zero => simp [q2]
      | succ u =>
        rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
        have h1 : (Nat.testBit (u + 1) ∘ Nat.succ) = Nat.testBit ((u + 1) / 2) :=
          funext fun i => Nat.testBit_succ (u + 1) i
        have qe : q2 (k + 1) (u + 1) = (u + 1) % 2 + q2 k ((u + 1) / 2) := rfl
        cases hb : (u + 1).testBit 0
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, List.length_map, ih, qe]
          rw [Nat.testBit_zero] at hb; simp at hb; omega
        · simp only [h1, ↓reduceIte, List.length_cons, List.length_map, ih, qe]
          rw [Nat.testBit_zero] at hb; simp at hb; omega
  simp only [he, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), x9, ← hp n m,
    hr n, List.filter_map, List.length_map]; rfl
private lemma b9 {n m : ℕ} (hm0 : 0 < m) (hmn : m < 2 ^ n) : (q8 n m).Nonempty :=
  have hm : m ≠ 0 := by omega
  ⟨⟨m.log2, (Nat.log2_lt hm).mpr hmn⟩, k5.mpr (Nat.testBit_log2 hm)⟩
private def o1 {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  (List.finRange n).foldl (fun ac i => if i ∈ s then ac ||| (1 <<< i.1) else ac) 0
private lemma ff {n : ℕ} (s : Finset (Fin n)) (k : ℕ) :
    (o1 s).testBit k = decide (∃ h : k < n, (⟨k, h⟩ : Fin n) ∈ s) := by
  have hgo : ∀ (l : List (Fin n)) (ac : ℕ),
      (l.foldl (fun a i => if i ∈ s then a ||| (1 <<< i.1) else a) ac).testBit k =
        (ac.testBit k || l.any fun i => decide (i ∈ s ∧ i.1 = k)) := fun l => by
    induction l with
    | nil => simp
    | cons i is ih =>
      intro ac; by_cases hi : i ∈ s
      · rw [List.foldl_cons, if_pos hi, ih, Nat.testBit_or, Nat.one_shiftLeft,
          Nat.testBit_two_pow, List.any_cons, Bool.or_assoc]; simp [hi]
      · simp only [List.foldl_cons, hi, ↓reduceIte, ih, List.any_cons, false_and, decide_false,
          Bool.false_or]
  rw [o1, hgo, Nat.zero_testBit, Bool.false_or]
  by_cases hp : ∃ h : k < n, (⟨k, h⟩ : Fin n) ∈ s
  · obtain ⟨hk, hm⟩ := hp; rw [decide_eq_true ⟨hk, hm⟩]
    exact List.any_eq_true.mpr ⟨⟨k, hk⟩, List.mem_finRange _, decide_eq_true ⟨hm, rfl⟩⟩
  · rw [decide_eq_false hp, Bool.eq_false_iff]; intro h
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
    obtain ⟨h1, rfl⟩ := of_decide_eq_true hi; exact hp ⟨i.2, h1⟩
private lemma g9 {n : ℕ} (s : Finset (Fin n)) : q8 n (o1 s) = s := by
  ext i; simp [k5, ff]
private lemma qw {n : ℕ} (s : Finset (Fin n)) : o1 s < 2 ^ n :=
  if h : o1 s = 0 then h ▸ Nat.two_pow_pos n
  else (Nat.log2_lt h).mp (of_decide_eq_true (ff s _ ▸ Nat.testBit_log2 h)).1
private lemma fg {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) : 0 < o1 s :=
  Nat.pos_of_ne_zero fun e => hs.ne_empty (by rw [← g9 s, e]; ext; simp [k5])
private lemma k4 (k : ℕ) : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
private lemma wx {a k : ℕ} : ((m1 a).testBit k = true) ↔ k = a := by
  rw [m1, k4, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
private lemma r8 {n : ℕ} (a : Fin n) : q8 n (m1 a.1) = {a} := by
  ext i; simp only [k5, wx, mem_singleton, Fin.ext_iff]
private lemma f3 {n : ℕ} (a b : Fin n) : q8 n (m2 a.1 b.1) = {a, b} := by
  ext i; simp only [k5, m2, Nat.testBit_or, Bool.or_eq_true, wx, mem_insert,
    mem_singleton, Fin.ext_iff]
private lemma v8 {n : ℕ} (a b c : Fin n) : q8 n (m3 a.1 b.1 c.1) = {a, b, c} := by
  ext i; simp only [k5, m3, m2, Nat.testBit_or, Bool.or_eq_true, wx, mem_insert,
    mem_singleton, Fin.ext_iff, or_assoc]
private lemma cc {n : ℕ} (a b c d : Fin n) :
    q8 n (m4 a.1 b.1 c.1 d.1) = {a, b, c, d} := by
  ext i; simp only [k5, m4, m3, m2, Nat.testBit_or, Bool.or_eq_true, wx, mem_insert,
    mem_singleton, Fin.ext_iff, or_assoc]
private lemma u9 {n a : ℕ} (ha : a < n) : m1 a < 2 ^ n := by
  rw [m1, k4]; exact Nat.pow_lt_pow_right (by omega) ha
private def o5 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, t => if Nat.testBit t k then match o5 k t with
    | [] => [Nat.shiftLeft 1 k]
    | h :: s => Nat.shiftLeft 1 k :: (h :: s ++ (h :: s).map (Nat.lor · (Nat.shiftLeft 1 k)))
    else o5 k t
private lemma fh {n t s : ℕ} (ht : t < 2 ^ n) :
    s ∈ o5 n t ↔ 0 < s ∧ q5 s t = true := by
  have hso : ∀ a b, q5 (a ||| b) t = true ↔ q5 a t = true ∧ q5 b t = true := by
    have hsb (x : ℕ) : q5 x t = true ↔ ∀ i, x.testBit i = true → t.testBit i = true := by
      simp only [q5e]
      refine ⟨fun e i hx => by simpa [hx] using congrArg (·.testBit i) e, fun h =>
        Nat.eq_of_testBit_eq fun i => ?_⟩
      rw [Nat.testBit_and]; cases hx : x.testBit i
      · rfl
      · exact Bool.and_eq_true_iff.mpr ⟨rfl, h i hx⟩
    exact fun a b => by simp only [hsb, Nat.testBit_or, Bool.or_eq_true, or_imp, forall_and]
  have h1k : ∀ k, q5 (1 <<< k) t = t.testBit k := fun k => by
    cases hk : t.testBit k
    · exact Bool.eq_false_iff.mpr fun h => by
        simpa [k4, hk] using congrArg (·.testBit k) (q5e.mp h)
    · exact q5e.mpr (Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_and, k4, Nat.testBit_two_pow]
        by_cases e : k = i
        · subst e; simp [hk]
        · simp [e])
  have haux : ∀ k, s ∈ o5 k t ↔ 0 < s ∧ s < 2 ^ k ∧ q5 s t = true := fun k => by
    induction k generalizing s with
    | zero => simp [o5]; omega
    | succ k ih =>
      have pk : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hnb : ∀ {x}, x < 2 ^ (k + 1) → x.testBit k = false → x < 2 ^ k := fun {x} hx hk => by
        by_contra hge; rw [Nat.pow_succ, Nat.mul_two] at hx
        have hd : x / 2 ^ k = 1 := Nat.le_antisymm
          (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by omega)))
          ((Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega))
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd] at hk; cases hk
      cases hk : t.testBit k
      · simp only [o5, hk, Bool.false_eq_true, ↓reduceIte, ih]
        exact ⟨fun ⟨a, b, c⟩ => ⟨a, b.trans pk, c⟩, fun ⟨a, b, c⟩ =>
          ⟨a, hnb b (by simpa [hk] using congrArg (·.testBit k) (q5e.mp c)), c⟩⟩
      · have ho : o5 (k + 1) t = (1 <<< k) :: (o5 k t ++ (o5 k t).map (· ||| (1 <<< k))) := by
          change (if t.testBit k then _ else _) = _; rw [if_pos hk]; cases o5 k t <;> rfl
        simp only [ho, List.mem_cons, List.mem_append, List.mem_map, ih]
        refine ⟨?_, fun ⟨s0, sl, st⟩ => ?_⟩
        · rintro (rfl | ⟨a, b, c⟩ | ⟨x, ⟨_, b, c⟩, rfl⟩)
          · exact ⟨(k4 k).symm ▸ Nat.two_pow_pos k, (k4 k).symm ▸ pk, (h1k k).trans hk⟩
          · exact ⟨a, b.trans pk, c⟩
          · exact ⟨Nat.pos_of_ne_zero fun e => by simpa [k4] using congrArg (·.testBit k) e,
              Nat.or_lt_two_pow (b.trans pk) ((k4 k).symm ▸ pk),
              (hso _ _).mpr ⟨c, (h1k k).trans hk⟩⟩
        · cases hsk : s.testBit k
          · exact .inr (.inl ⟨s0, hnb sl hsk, st⟩)
          · let x := s ^^^ (1 <<< k)
            have hsx : x ||| (1 <<< k) = s := Nat.eq_of_testBit_eq fun i => by
              simp only [x, Nat.testBit_or, Nat.testBit_xor, k4, Nat.testBit_two_pow]
              by_cases e : k = i
              · subst e; simp [hsk]
              · simp [e]
            rcases eq_or_ne x 0 with x0 | x0
            · exact .inl (by rw [← hsx, x0, Nat.zero_or])
            · exact .inr (.inr ⟨x, ⟨Nat.pos_of_ne_zero x0,
                hnb (Nat.xor_lt_two_pow sl ((k4 k).symm ▸ pk)) (by simp [x, k4, hsk]),
                ((hso _ _).mp (hsx.symm ▸ st)).1⟩, hsx⟩)
  exact (haux n).trans ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, kq ht c, c⟩⟩
private def fx : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && fx xs
private lemma v0 {n k : ℕ} {l : List ℕ}
    (h : (fx l && l.all (· < 2 ^ n) && l.all (q2 n · == k)) = true) :
    l.Nodup ∧ (∀ x ∈ l, x < 2 ^ n) ∧ ∀ x ∈ l, q2 n x = k := by
  have hnd : ∀ {s : List ℕ}, fx s = true → s.Nodup := by
    intro s; induction s with
    | nil => exact fun _ => .nil
    | cons x xs ih =>
      simp only [fx, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not]
      exact fun ⟨a, b⟩ => List.nodup_cons.mpr ⟨a, ih b⟩
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨hnd h.1.1, h.1.2, h.2⟩
private inductive BT | e | nd (b : Bool) (l r : BT)
private def cx (b : Bool) : BT → BT → BT
  | .e, r => .nd b .e r
  | .nd c x y, r => .nd b (.nd c x y) r
private def fk (b : Bool) (l : BT) : BT → BT
  | .e => .nd b l .e
  | .nd c x y => .nd b l (.nd c x y)
private def u0 : ℕ → ℕ → BT → BT
  | _, 0, .e => .nd true .e .e
  | _, 0, .nd _ l r => .nd true l r
  | 0, _ + 1, t => t
  | k + 1, m + 1, .e => if Nat.beq (Nat.mod m 2) 0 then fk false .e (u0 k (Nat.div m 2) .e)
    else cx false (u0 k (Nat.div m 2) .e) .e
  | k + 1, m + 1, .nd b l r => if Nat.beq (Nat.mod m 2) 0 then fk b l (u0 k (Nat.div m 2) r)
    else cx b (u0 k (Nat.div m 2) l) r
private def f6 (k : ℕ) : List ℕ → BT → BT
  | [], t => t
  | x :: xs, t => match u0 k x t with
    | .e => f6 k xs .e
    | .nd b l r => f6 k xs (.nd b l r)
private def y5 : BT → List ℕ
  | .e => []
  | .nd b l r =>
    (if b then [0] else []) ++ (y5 l).map (2 * · + 2) ++ (y5 r).map (2 * · + 1)
private def wN {α} (x : ℕ) (k : ℕ → α) : α := match x with | 0 => k 0 | u + 1 => k (u + 1)
private lemma a9 {α} (x : ℕ) (k : ℕ → α) : wN x k = k x := by cases x <;> rfl
private def wK (l : List ℕ) (k : List ℕ → List ℕ) : List ℕ :=
  match l with | [] => k [] | h :: t => k (h :: t)
private lemma js (l : List ℕ) (k : List ℕ → List ℕ) : wK l k = k l := by cases l <;> rfl
private def u4 (p : ℕ → Bool) (s d : ℕ) : BT → List ℕ → List ℕ
  | .e, ac => ac
  | .nd b l r, ac =>
    let a := wN (Nat.mul 2 d) fun e => wN (Nat.add s d) fun u =>
      wK (u4 p u e r ac) fun q => wN (Nat.add s e) fun w => u4 p w e l q
    if b && p s then s :: a else a
private lemma fi (p : ℕ → Bool) (t : BT) :
    ∀ s d ac, u4 p s d t ac = ((y5 t).map (s + d * ·)).filter p ++ ac := by
  induction t with
  | e => simp [u4, y5]
  | nd b l r ihl ihr =>
    intro s d ac
    have hl : ((y5 l).map (2 * · + 2)).map (s + d * ·) = (y5 l).map (s + 2 * d + 2 * d * ·) := by
      rw [List.map_map]; exact List.map_congr_left fun _ _ => by dsimp; ring
    have hr : ((y5 r).map (2 * · + 1)).map (s + d * ·) = (y5 r).map (s + d + 2 * d * ·) := by
      rw [List.map_map]; exact List.map_congr_left fun _ _ => by dsimp; ring
    cases b <;> cases hs : p s <;> simp [u4, a9, js, y5, ihl, ihr, List.map_append,
      List.filter_append, hl, hr, hs, List.append_assoc]
private def o8 (n : ℕ) : List ℕ → BT → BT
  | [], t => t
  | x :: xs, t => match f6 n (o5 n x) t with
    | .e => o8 n xs .e
    | .nd b l r => o8 n xs (.nd b l r)
private def v9 (n : ℕ) (ts : List ℕ) : List ℕ := u4 (fun _ => true) 0 1 (o8 n ts .e) []
private def qx (n : ℕ) (ts : List ℕ) (p : ℕ → Bool) : List ℕ := u4 p 0 1 (o8 n ts .e) []
private lemma r4 (n : ℕ) (ts : List ℕ) : v9 n ts = y5 (o8 n ts .e) := by simp [v9, fi]
private def j5 : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | _, _, [] => 0
  | c + 1, m, t :: ts => if q5 m t then Nat.succ (j5 c m ts) else j5 (c + 1) m ts
private lemma fl (m : ℕ) :
    ∀ c ts, j5 c m ts = min c (ts.filter (q5 m ·)).length := by
  intro c; induction c with
  | zero => simp [j5]
  | succ c ih =>
    intro ts; induction ts with
    | nil => simp [j5]
    | cons t ts iht =>
      cases h : q5 m t
      · simp only [j5, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, iht]
      · simp only [j5, List.filter_cons, h, ↓reduceIte, List.length_cons, ih]; omega
private def az (n : ℕ) (ts : List ℕ) (k : ℕ) : ℕ := (qx n ts (q2 n · == k)).length
private lemma kk (n : ℕ) (ts : List ℕ) : (v9 n ts).Nodup := by
  have h : ∀ t, (y5 t).Nodup := fun t => by
    induction t with
    | e => exact .nil
    | nd b l r ihl ihr =>
      have nl : ((y5 l).map (2 * · + 2)).Nodup := ihl.map fun _ _ e => by omega
      have nr : ((y5 r).map (2 * · + 1)).Nodup := ihr.map fun _ _ e => by omega
      have nb : (if b then [0] else []).Nodup := by cases b <;> simp
      refine (nb.append nl ?_).append nr ?_ <;> rw [List.disjoint_left] <;> intro x h1 h2
      · cases b <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_singleton,
          List.not_mem_nil] at h1; obtain ⟨a, _, e⟩ := List.mem_map.mp h2; omega
      · obtain ⟨c, _, ec⟩ := List.mem_map.mp h2
        rcases List.mem_append.mp h1 with h0 | hl
        · cases b <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_singleton,
            List.not_mem_nil] at h0; omega
        · obtain ⟨a, _, ea⟩ := List.mem_map.mp hl; omega
  exact r4 n ts ▸ h _
private lemma jt : ∀ k {x} t m, x < 2 ^ k →
    (m ∈ y5 (u0 k x t) ↔ m = x ∨ m ∈ y5 t) := by
  have hL (b : Bool) (l r : BT) : cx b l r = .nd b l r := by cases l <;> rfl
  have hR (b : Bool) (l r : BT) : fk b l r = .nd b l r := by cases r <;> rfl
  have step (b : Bool) (l r l' r' : BT) (x m : ℕ)
      (h : ∀ y, y ∈ (y5 l').map (2 * · + 2) ++ (y5 r').map (2 * · + 1) ↔
        y = x ∨ y ∈ (y5 l).map (2 * · + 2) ++ (y5 r).map (2 * · + 1)) :
      m ∈ y5 (.nd b l' r') ↔ m = x ∨ m ∈ y5 (.nd b l r) := by
    simp only [y5, List.append_assoc, List.mem_append, h, or_left_comm]
  have z0 (t : BT) (m : ℕ) : m ∈ y5 (u0 0 0 t) ↔ m = 0 ∨ m ∈ y5 t := by
    cases t with
    | e => simp [u0, y5]
    | nd b l r => cases b <;> simp [u0, y5]
  intro k; induction k with
  | zero => intro x t m hx; obtain rfl : x = 0 := by simp at hx; omega
            exact z0 t m
  | succ k ih =>
    intro x t m hx; cases x with
    | zero => cases t with | e => exact z0 .e m | nd b l r => exact z0 (.nd b l r) m
    | succ u =>
      have hu : u / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
      have go (b : Bool) (l r : BT) : m ∈ y5 (if u % 2 == 0 then fk b l (u0 k (u / 2) r)
            else cx b (u0 k (u / 2) l) r) ↔ m = u + 1 ∨ m ∈ y5 (.nd b l r) := by
        by_cases he : u % 2 = 0
        · rw [if_pos (beq_iff_eq.mpr he), hR]
          refine step b l r l _ (u + 1) m fun y => ?_
          simp only [List.mem_append, List.mem_map, fun z => ih r z hu]; constructor
          · rintro (hl | ⟨a, rfl | ar, rfl⟩)
            exacts [.inr (.inl hl), .inl (by omega), .inr (.inr ⟨a, ar, rfl⟩)]
          · rintro (rfl | hl | ⟨a, ar, rfl⟩)
            exacts [.inr ⟨u / 2, .inl rfl, by omega⟩, .inl hl, .inr ⟨a, .inr ar, rfl⟩]
        · rw [if_neg (by rw [beq_iff_eq]; exact he), hL]
          refine step b l r _ r (u + 1) m fun y => ?_
          simp only [List.mem_append, List.mem_map, fun z => ih l z hu]; constructor
          · rintro (⟨a, rfl | al, rfl⟩ | hr)
            exacts [.inl (by omega), .inr (.inl ⟨a, al, rfl⟩), .inr (.inr hr)]
          · rintro (rfl | ⟨a, al, rfl⟩ | hr)
            exacts [.inl ⟨u / 2, .inl rfl, by omega⟩, .inl ⟨a, .inr al, rfl⟩, .inr hr]
      have nm (x y : ℕ) : Nat.mod x y = x % y := rfl
      have nd (x y : ℕ) : Nat.div x y = x / y := rfl
      cases t with
      | e => simpa [u0, nQ, nm, nd, y5] using go false .e .e
      | nd b l r => simpa [u0, nQ, nm, nd] using go b l r
private lemma f8 {n : ℕ} {ts : List ℕ} (hts : ∀ t ∈ ts, t < 2 ^ n) (m : ℕ) :
    m ∈ v9 n ts ↔ 0 < m ∧ ∃ t ∈ ts, q5 m t = true := by
  have h1 : ∀ (l : List ℕ) (tr : BT), (∀ x ∈ l, x < 2 ^ n) →
      (m ∈ y5 (f6 n l tr) ↔ m ∈ y5 tr ∨ m ∈ l) := fun l => by
    induction l with
    | nil => simp [f6]
    | cons x xs ih =>
      intro tr hl
      have eq : f6 n (x :: xs) tr = f6 n xs (u0 n x tr) := by
        simp only [f6]; cases u0 n x tr <;> rfl
      rw [eq, ih _ fun y hy => hl y (List.mem_cons_of_mem x hy),
        jt n tr m (hl x List.mem_cons_self), List.mem_cons, or_comm (a := m = x), or_assoc]
  have h2 : ∀ (l : List ℕ) (tr : BT), (∀ t ∈ l, t < 2 ^ n) →
      (m ∈ y5 (o8 n l tr) ↔ m ∈ y5 tr ∨ 0 < m ∧ ∃ t ∈ l, q5 m t = true) := fun l => by
    induction l with
    | nil => simp [o8]
    | cons t tl ih =>
      intro tr hl; have tl' := hl t List.mem_cons_self
      have eq : o8 n (t :: tl) tr = o8 n tl (f6 n (o5 n t) tr) := by
        simp only [o8]; cases f6 n (o5 n t) tr <;> rfl
      rw [eq, ih _ fun y hy => hl y (List.mem_cons_of_mem t hy),
        h1 _ tr fun x hx => kq tl' ((fh tl').mp hx).2, fh tl']
      simp only [List.mem_cons, exists_eq_or_imp]
      exact ⟨fun h => h.elim (fun g => g.elim .inl fun ⟨a, b⟩ => .inr ⟨a, .inl b⟩)
          fun ⟨a, b⟩ => .inr ⟨a, .inr b⟩,
        fun h => h.elim (.inl ∘ .inl) fun ⟨a, g⟩ =>
          g.elim (fun b => .inl (.inr ⟨a, b⟩)) fun b => .inr ⟨a, b⟩⟩
  rw [r4]; simpa [y5] using h2 ts .e hts
private lemma wk (n : ℕ) (ts : List ℕ) (p : ℕ → Bool) :
    (v9 n ts).filter p = qx n ts p := by simp [r4, qx, fi]
private def fL0 : List ℕ → List ℕ → List ℕ
  | [], a => a.reverse
  | 0 :: t, a => fL0 t (0 :: a)
  | (n + 1) :: t, a => fL0 t ((n + 1) :: a)
private def wL {α} (k : List ℕ → α) (l _ : List ℕ) : α :=
  match fL0 l [] with | [] => k [] | h :: t => k (h :: t)
private lemma a0 {α} (k : List ℕ → α) (l : List ℕ) : wL k l [] = k l := by
  have e : ∀ s a, fL0 s a = a.reverse ++ s := fun s => by
    induction s with | nil => simp [fL0] | cons x xs ih => intro a; cases x <;> simp [fL0, ih]
  unfold wL; rw [e l [], List.reverse_nil, List.nil_append]; cases l <;> rfl
private lemma k9 {n : ℕ} {ts : List ℕ} (hts : ∀ t ∈ ts, t < 2 ^ n) :
    ∀ m ∈ v9 n ts, m < 2 ^ n := fun _ hm =>
  let ⟨_, _, ht, hs⟩ := (f8 hts _).mp hm; kq (hts _ ht) hs
private lemma zk {n : ℕ} (ts : List ℕ) (hts : ∀ t ∈ ts, t < 2 ^ n) :
    q1 n (v9 n ts) = q9 (q1 n ts) := by
  ext s; simp only [q1, q9, List.mem_toFinset, List.mem_map, f8 hts,
    mem_biUnion, mem_erase, mem_powerset, ← nonempty_iff_ne_empty]
  exact ⟨fun ⟨m, ⟨m0, t, ht, hs⟩, e⟩ => ⟨_, ⟨t, ht, rfl⟩, e ▸ b9 m0 (kq (hts t ht) hs),
      e ▸ (u5 (kq (hts t ht) hs)).mp hs⟩,
    fun ⟨_, ⟨t, ht, rfl⟩, hn, hs⟩ => ⟨o1 s, ⟨fg hn, t, ht,
      (u5 (qw s)).mpr ((g9 s).symm ▸ hs)⟩, g9 s⟩⟩
private lemma cg {n : ℕ} {bs : List ℕ} (hbs : ∀ b ∈ bs, b < 2 ^ n) {m : ℕ} (hm : m < 2 ^ n) :
    (decide (0 < m) && bs.any (q5 m ·)) = true ↔ q8 n m ∈ q9 (q1 n bs) := by
  rw [← zk bs hbs, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, ← f8 hbs, z4]
  exact ⟨fun h => ⟨m, h, rfl⟩, fun ⟨x, hx, e⟩ => k6 (k9 hbs x hx) hm e ▸ hx⟩
private lemma fq {n : ℕ} (ts : List ℕ) (hts : ∀ t ∈ ts, t < 2 ^ n) (k : ℕ) :
    ((q9 (q1 n ts)).filter (·.card = k)).card = az n ts k := by
  rw [← zk ts hts, az, ← wk]
  have he : (q1 n (v9 n ts)).filter (·.card = k) =
      (((v9 n ts).filter (q2 n · == k)).map (q8 n)).toFinset := by
    ext s; simp only [z4, mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨fun ⟨⟨m, hm, e⟩, c⟩ => ⟨m, ⟨hm, (x5 n m).symm.trans (e ▸ c)⟩, e⟩,
      fun ⟨m, ⟨hm, c⟩, e⟩ => ⟨⟨m, hm, e⟩, e ▸ (x5 n m).trans c⟩⟩
  rw [he, List.toFinset_card_of_nodup (((kk n ts).filter _).map_on fun a ha b hb h =>
    k6 (k9 hts a (mQ ha))
      (k9 hts b (mQ hb)) h), List.length_map]
private lemma ch {n d : ℕ} (C : Finset (Finset (Fin n))) (ts : List ℕ)
    (hok : ts.Nodup ∧ (∀ t ∈ ts, t < 2 ^ n) ∧ ∀ t ∈ ts, q2 n t = d + 1)
    (hC : C = q9 (q1 n ts)) (e : Finset (Fin n)) :
    (C.filter fun t => t.card = d + 1 ∧ e ⊆ t).card = (ts.filter (q5 (o1 e) ·)).length := by
  have heq : C.filter (fun t => t.card = d + 1 ∧ e ⊆ t) =
      ((ts.filter (q5 (o1 e) ·)).map (q8 n)).toFinset := by
    rw [hC]; ext r; simp only [q9, mem_filter, mem_biUnion, z4, mem_erase,
      mem_powerset, List.mem_toFinset, List.mem_map, List.mem_filter]
    refine ⟨fun ⟨⟨_, ⟨t, ht, rfl⟩, _, hs⟩, rc, er⟩ => ?_, fun ⟨t, ⟨ht, hs⟩, q⟩ => ?_⟩
    · have eq := eq_of_subset_of_card_le hs (by rw [x5, hok.2.2 t ht, rc])
      exact ⟨t, ⟨ht, (u5 (qw e)).mpr ((g9 e).symm ▸ eq ▸ er)⟩, eq.symm⟩
    · subst q; have ct := (x5 n t).trans (hok.2.2 t ht)
      exact ⟨⟨_, ⟨t, ht, rfl⟩, (card_pos.mp (by omega)).ne_empty, Subset.refl _⟩, ct,
        g9 e ▸ (u5 (qw e)).mp hs⟩
  rw [heq, List.toFinset_card_of_nodup ((hok.1.filter _).map_on fun a ha b hb h =>
    k6 (hok.2.1 a (mQ ha)) (hok.2.1 b (mQ hb)) h),
    List.length_map]
private def fm (n : ℕ) (ts bt : List ℕ) : Bool :=
  wL (fun bd => bd.all bt.contains && bt.all bd.contains)
    (qx n ts fun m => q2 n m == 3 && j5 2 m ts == 1) []
private lemma fo {n : ℕ} (K : FinSimplicialComplex (Fin n)) (ts bt : List ℕ)
    (hok : ts.Nodup ∧ (∀ t ∈ ts, t < 2 ^ n) ∧ ∀ t ∈ ts, q2 n t = 4)
    (hK : K.faces = q9 (q1 n ts)) (h : fm n ts bt = true) :
    boundaryFacets 3 K = q1 n bt := by
  rw [fm, a0] at h; obtain ⟨h1, h2⟩ := bQ h
  ext s; rw [boundaryFacets, mem_filter, ch K.faces ts hok hK, hK, ← zk ts hok.2.1, z4, z4]
  have hf : ∀ m, m ∈ qx n ts (fun m => q2 n m == 3 && j5 2 m ts == 1) ↔
      m ∈ v9 n ts ∧ q2 n m = 3 ∧ (ts.filter (q5 m ·)).length = 1 := fun m => by
    rw [← wk]; simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, fl]
    exact and_congr_right fun _ => and_congr_right fun _ => by omega
  constructor
  · rintro ⟨⟨m, hm, rfl⟩, hc, hd⟩
    rw [k6 (qw _) (k9 hok.2.1 m hm) (g9 _)] at hd
    exact ⟨m, List.mem_of_elem_eq_true (aQ h1 m
      ((hf m).mpr ⟨hm, (x5 n m).symm.trans hc, hd⟩)), rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hc, hp, hd⟩ := (hf m).mp (List.mem_of_elem_eq_true (aQ h2 m hm))
    exact ⟨⟨m, hc, rfl⟩, (x5 n m).trans hp, by rwa [k6 (qw _) (k9 hok.2.1 m hc) (g9 _)]⟩
private lemma xj {n d : ℕ} (K : FinSimplicialComplex (Fin n)) (bs : List ℕ)
    (hbd : boundaryFacets d K = q1 n bs) : boundary d K = q9 (q1 n bs) := by
  ext s; simp only [boundary, hbd, q9, mem_filter, mem_biUnion, mem_erase, mem_powerset]
  exact ⟨fun ⟨hs, t, ht, hst⟩ => ⟨t, ht, (K.nonempty_of_mem s hs).ne_empty, hst⟩,
    fun ⟨t, ht, hn, hst⟩ => ⟨K.down_closed t (fQ (hbd ▸ ht)).1 s hst
      (nonempty_iff_ne_empty.mpr hn), t, ht, hst⟩⟩
private lemma fu {n : ℕ} (K : FinSimplicialComplex (Fin n)) (ts : List ℕ)
    (hne : ts ≠ []) (hok : ts.Nodup ∧ (∀ t ∈ ts, t < 2 ^ n) ∧ ∀ t ∈ ts, q2 n t = 4)
    (hK : K.faces = q9 (q1 n ts)) : IsPure 3 K := by
  have mem4 : ∀ {t}, t ∈ ts → q8 n t ∈ K.faces := fun {t} ht => by
    have ct := (x5 n t).trans (hok.2.2 t ht); rw [hK]
    exact mem_biUnion.mpr ⟨_, z4.mpr ⟨t, ht, rfl⟩,
      mem_erase.mpr ⟨(card_pos.mp (by omega)).ne_empty, mem_powerset.mpr (Subset.refl _)⟩⟩
  refine ⟨⟨_, mem4 (List.head_mem hne)⟩, fun s ⟨hs, hmax⟩ => ?_⟩
  rw [hK] at hs; obtain ⟨_, ht, hp⟩ := mem_biUnion.mp hs; obtain ⟨t, htm, rfl⟩ := z4.mp ht
  rw [hmax _ (mem4 htm) (mem_powerset.mp (mem_erase.mp hp).2), x5, hok.2.2 t htm]
private lemma gb {n : ℕ} (K : FinSimplicialComplex (Fin n)) (bt : List ℕ)
    (hb : ∀ b ∈ bt, b < 2 ^ n) (hB : boundaryFacets 3 K = q1 n bt)
    (hok : (List.range n).all (fun v => bt.any (q5 (m1 v) ·)) = true) :
    HasNoInteriorVertices 3 K := fun v _ => by
  obtain ⟨b, hbm, hs⟩ := List.any_eq_true.mp (aQ hok v.1 (List.mem_range.mpr v.2))
  rw [xj K bt hB, ← zk bt hb, ← r8 v]
  exact z4.mpr ⟨m1 v.1, (f8 hb _).mpr ⟨by rw [m1, k4]; exact Nat.two_pow_pos v.1, b, hbm, hs⟩, rfl⟩
private lemma sy {n : ℕ} {a b : List ℕ} (h : (a.all b.contains && b.all a.contains) = true) :
    q1 n a = q1 n b := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  ext s; simp only [z4]
  exact ⟨fun ⟨m, hm, e⟩ => ⟨m, h.1 m hm, e⟩, fun ⟨m, hm, e⟩ => ⟨m, h.2 m hm, e⟩⟩
private def s8 : List (Bool × ℕ × ℕ × ℕ × ℕ) := [
  (false,0,3,4,12),(false,0,4,12,5),(false,0,5,12,6),(false,0,6,12,7),(false,0,7,12,8),
  (false,0,8,12,9),(false,0,7,8,2),(true,0,7,2,6),(true,0,2,6,8),(true,0,6,5,8),(true,0,8,5,9),
  (true,0,5,4,9),(true,0,4,9,10),(true,0,9,10,12),(false,0,10,12,11),(false,3,4,12,1),
  (true,4,12,1,5),(true,5,12,1,6),(true,6,12,1,7),(true,7,12,1,8),(true,8,12,1,9),(true,9,12,1,10),
  (true,10,12,1,11),(false,1,3,4,15),(true,1,4,5,15),(true,1,3,12,15),(true,1,12,11,15),
  (true,1,15,5,11),(true,1,5,6,11),(true,1,11,6,10),(true,1,10,6,9),(true,1,6,7,9),(true,6,7,2,9),
  (true,6,9,2,10),(true,9,10,2,4),(true,4,10,2,3),(false,5,8,9,13),(true,5,8,6,13),
  (true,5,6,11,13),(true,8,9,1,13),(true,6,11,10,13),(true,10,11,0,13),(false,5,9,13,14),
  (true,5,13,11,14),(true,11,13,0,14),(true,9,13,1,14),(true,13,14,0,1)]
private def y9 : List ℕ := [
  1049,4121,4145,4193,4289,4481,4865,389,197,325,353,801,561,1553,5633,7169,4122,4146,4194,4290,
  4482,4866,5634,7170,32794,32818,36874,38914,34850,2146,3138,1602,706,708,1604,1556,1052,8992,
  8544,10336,8962,11328,11265,25120,26656,26625,25090,24579]
private def ah : List ℕ := [
  1049,4121,4145,4193,4289,4481,4865,389,197,325,353,801,561,1553,5633,7169,4122,4146,4194,4290,
  4482,4866,5634,7170,30,54,4110,6150,2086,2146,3138,1602,706,708,1604,1556,1052,8992,8544,10336,
  8962,11328,11265,25120,26656,26625,25090,24579]
private def au : List ℕ := [8195,16387,1033,4105,9217,6145,18433,386,642,8450,16898,28,1036,532,
  324,1092,388,644,32792,36872,560,32816,16928,18464,34848,8512,9280,38912]
private def ak : List ℕ := [8195,16387,1033,4105,9217,6145,18433,386,642,8450,16898,1036,4108,52,
  532,2084,324,1092,388,644,6148,560,16928,18464,8512,9280]
private def aj : List ℕ := [25,4113,4129,4161,4225,4353,385,133,69,97,289,49,529,1537,5121,4120,
  4114,4130,4162,4226,4354,4610,5122,26,50,4106,6146,38,98,2114,1090,194,196,580,1540,1044,800,352,
  2144,770,3136,3073,8736,10272,10241,8706,24577]
private def f0 : List (ℕ × ℕ) := [(5,261),(17,1041),(33,545),(129,193),(65,321),(257,769),
  (513,4609),(10,14),(18,22),(34,2082),(66,578),(4098,4102),(6,2054),(2050,3074),(1026,1538),
  (4112,4144),(288,8480),(4128,4192),(96,8288),(8224,24608),(2112,10304),(4160,4288),(192,704),
  (576,1600),(4224,4480),(4352,4864),(768,8960),(4608,5632),(1536,1552),(1040,1048),(24,28),
  (8704,25088),(5120,7168),(3072,11264),(10240,26624),(24576,24578)]
private def x4 (v : Fin 16) : ℤ × ℤ :=
  if v.1 < 8 then
    if v.1 < 4 then
      if v.1 < 2 then if v.1 = 0 then (-1, -4) else (-5, -1)
      else if v.1 = 2 then (-16, 0) else (0, -16)
    else
      if v.1 < 6 then if v.1 = 4 then (0, 16) else (3, 4)
      else if v.1 = 6 then (-10, -2) else (-9, 0)
  else
    if v.1 < 12 then
      if v.1 < 10 then if v.1 = 8 then (-9, -1) else (-5, 3)
      else if v.1 = 10 then (-7, -5) else (4, -1)
    else
      if v.1 < 14 then if v.1 = 12 then (5, -5) else (-6, -3)
      else if v.1 = 14 then (-1, 0) else (16, 0)
private lemma jj : y9.Nodup ∧ (∀ t ∈ y9, t < 2 ^ 16) ∧
    ∀ t ∈ y9, q2 16 t = 4 := v0 rfl
private lemma x7 : ah.Nodup ∧ (∀ t ∈ ah, t < 2 ^ 15) ∧
    ∀ t ∈ ah, q2 15 t = 4 := v0 rfl
private lemma yy : au.Nodup ∧ (∀ t ∈ au, t < 2 ^ 16) ∧
    ∀ t ∈ au, q2 16 t = 3 := v0 rfl
private lemma g4 : ak.Nodup ∧ (∀ t ∈ ak, t < 2 ^ 15) ∧
    ∀ t ∈ ak, q2 15 t = 3 := v0 rfl
private def oj (m : ℕ) : ℕ := (m &&& (2 ^ 15 - 1)) ||| (if m.testBit 15 then m1 2 else 0)
private lemma gc (m : ℕ) : (q8 16 m).image typeIIQuot = q8 15 (oj m) := by
  ext j; simp only [mem_image, k5, oj, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, decide_eq_true j.2, Bool.and_true, Bool.or_eq_true]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩; by_cases h : i.1 < 15
    · exact .inl (by simpa [typeIIQuot, h] using hi)
    · have e : i.1 = 15 := by omega
      right; rw [e] at hi; simp [typeIIQuot, h, hi, wx]
  · rintro (h | h)
    · exact ⟨⟨j.1, by omega⟩, h, by simp [typeIIQuot, j.2]⟩
    · split_ifs at h with h15
      · simp only [m1, k4, Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact ⟨⟨15, by omega⟩, h15, Fin.ext (by simp [typeIIQuot, h])⟩
      · simp at h
private lemma gd {n : ℕ} [DecidableEq (Finset (Fin n))]
    (L : List (Fin n × Fin n × Fin n × Fin n)) :
    (L.map fun q => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n))).toFinset =
      q1 n (L.map fun q => m4 q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1) := by
  ext s; simp only [List.mem_toFinset, z4, List.mem_map]
  exact ⟨fun ⟨q, hq, e⟩ => ⟨_, ⟨q, hq, rfl⟩, (cc _ _ _ _).trans e⟩,
    fun ⟨_, ⟨q, hq, rfl⟩, e⟩ => ⟨q, hq, (cc _ _ _ _).symm.trans e⟩⟩
private lemma xx : parentBall16.faces = q9 (q1 16 y9) := by
  dsimp only [parentBall16, parentFacets16]; exact congrArg q9 (gd _)
private lemma j3 : counterexampleBall15.faces = q9 (q1 15 ah) := by
  dsimp only [counterexampleBall15, counterexampleFacets15]; exact congrArg q9 (gd _)
private def v4 (r : ℕ) : List ℕ → Option ℕ → Option ℕ
  | [], ac => ac
  | t :: ts, none => v4 r ts (if q5 r t then some t else none)
  | t :: ts, some x => if q5 r t then none else v4 r ts (some x)
private def d3 (fm t r : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let s := d3 fm t r k
    if Nat.testBit t k then wN (Nat.xor t (Nat.shiftLeft 1 k)) fun x =>
      if !(Nat.beq x r) && q5 fm x then x :: s else s
    else s
private def uF (n fm : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | _, _ :: _, [] => false
  | k + 1, ts, r :: q => match v4 r ts none with
    | some t => if Nat.beq (Nat.land k 15) 0 then
        wL (uF n fm k · (d3 fm t r n ++ q)) (ts.erase t) []
      else uF n fm k (ts.erase t) (d3 fm t r n ++ q)
    | none => uF n fm k ts q
private def uA : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: tl, r :: rs => match v4 r (a :: tl) none with
    | some t => if Nat.beq (Nat.mod rs.length 6) 0 then wL (uA · rs) ((a :: tl).erase t) []
      else uA ((a :: tl).erase t) rs
    | none => false
private def gp (n : ℕ) (ts : List ℕ) : Bool :=
  let l3 := qx n ts (q2 n · == 3)
  let bd := l3.filter (j5 2 · ts == 1)
  l3.all (fun r => decide (j5 3 r ts ≤ 2)) && uF n 0 200 ts bd &&
    (List.range n).all fun v =>
      uF n (m1 v) 80 (ts.filter (Nat.testBit · v)) (bd.filter (Nat.testBit · v))
private def qj (es ts : List ℕ) : List (ℕ × ℕ) → Option (List ℕ × List ℕ)
  | [] => some (es, ts)
  | (e, t) :: ops =>
    if q5 e t && es.contains e && (match v4 e ts none with | some x => Nat.beq x t | none => false)
    then if Nat.beq (Nat.mod ops.length 4) 0 then
      wL (fun a => wL (qj a · ops) (ts.erase t) []) (es.erase e) []
    else qj (es.erase e) (ts.erase t) ops else none
private def c9 (a b : List ℕ) : Bool := (a == b) || (a.all b.contains && b.all a.contains)
private def bK (n : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → ℕ →
    List ℕ × List ℕ × List ℕ × ℕ
  | [], a, b, c, d => (a.reverse, b.reverse, c.reverse, d)
  | m :: ms, a, b, c, d => match q2 n m with
    | 1 => bK n ms (m :: a) b c d | 2 => bK n ms a (m :: b) c d
    | 3 => bK n ms a b (m :: c) d | 4 => bK n ms a b c (Nat.succ d) | _ => bK n ms a b c d
private lemma bKL (n : ℕ) : ∀ ms a b c d, bK n ms a b c d =
    (a.reverse ++ ms.filter (q2 n · == 1), b.reverse ++ ms.filter (q2 n · == 2),
     c.reverse ++ ms.filter (q2 n · == 3), d + (ms.filter (q2 n · == 4)).length) := by
  intro ms; induction ms with
  | nil => simp [bK]
  | cons m ms ih =>
    intro a b c d
    rcases h : q2 n m with _ | _ | _ | _ | _ | k <;>
      simp [bK, h, ih, List.append_assoc, Nat.add_assoc, Nat.add_comm 1]
private def kh (l1 l2 l3 : List ℕ) : Bool :=
  match qj l2 (l3.filter (!aj.contains ·)) f0, bK 15 (v9 15 ak) [] [] [] 0 with
  | some (fe, ft), (s1, s2, s3, _) =>
    Nat.beq s1.length 15 && Nat.beq s2.length 39 && Nat.beq s3.length 26 &&
    c9 l1 s1 && c9 fe s2 && c9 ft s3
  | _, _ => false
private def s3 (ts : List ℕ) : List ℕ → List ℕ → Option (List ℕ)
  | [], a => some a.reverse
  | r :: rs, a => match j5 3 r ts with
    | 0 => s3 ts rs a | 1 => s3 ts rs (r :: a) | 2 => s3 ts rs a | _ => none
private lemma s3L (ts : List ℕ) : ∀ rs a, s3 ts rs a =
    if rs.all (fun r => decide (j5 3 r ts ≤ 2)) then
      some (a.reverse ++ rs.filter (j5 2 · ts == 1)) else none := by
  intro rs; induction rs with
  | nil => simp [s3]
  | cons r rs ih =>
    intro a; rw [List.all_cons]
    have h2 : j5 2 r ts = min 2 (j5 3 r ts) := by rw [fl, fl]; omega
    rcases h : j5 3 r ts with _ | _ | _ | k <;> simp [s3, h, h2, ih, List.append_assoc]
private def mB (n : ℕ) (ts bt : List ℕ) (a b c d : ℕ) (k : List ℕ → List ℕ → List ℕ → Bool) :
    Bool :=
  match bK n (v9 n ts) [] [] [] 0 with
  | (l1, l2, l3, d4) => (match s3 ts l3 [] with
      | none => false
      | some bd => bd.all bt.contains && bt.all bd.contains && uF n 0 200 ts bd &&
          (List.range n).all fun v =>
            uF n (m1 v) 80 (ts.filter (Nat.testBit · v)) (bd.filter (Nat.testBit · v))) &&
    Nat.beq l1.length a && Nat.beq l2.length b && Nat.beq l3.length c && Nat.beq d4 d && k l1 l2 l3
private lemma mBL {n a b c d : ℕ} {ts bt : List ℕ} {k : List ℕ → List ℕ → List ℕ → Bool}
    (h : mB n ts bt a b c d k = true) :
    fm n ts bt = true ∧ (az n ts 1 = a ∧ az n ts 2 = b ∧ az n ts 3 = c ∧ az n ts 4 = d) ∧
    gp n ts = true ∧ k (qx n ts (q2 n · == 1)) (qx n ts (q2 n · == 2))
      (qx n ts (q2 n · == 3)) = true := by
  unfold mB at h; rw [bKL] at h
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add, wk] at h
  rw [s3L] at h; set l3 := qx n ts (q2 n · == 3)
  have hle : l3.all (fun r => decide (j5 3 r ts ≤ 2)) = true := by
    cases g : l3.all (fun r => decide (j5 3 r ts ≤ 2))
    · simp [g] at h
    · rfl
  have flt : l3.filter (j5 2 · ts == 1) = qx n ts (fun m => q2 n m == 3 && j5 2 m ts == 1) := by
    simp only [l3, ← wk, List.filter_filter, Bool.and_comm]
  simp only [hle, ↓reduceIte, List.reverse_nil, List.nil_append, Bool.and_eq_true, nQ,
    beq_iff_eq] at h
  simp only [fm, gp, az, a0, ← flt, Bool.and_eq_true]
  exact ⟨h.1.1.1.1.1.1.1, ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩,
    ⟨⟨hle, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.2⟩
private lemma z16 : fm 16 y9 au = true ∧
    (az 16 y9 1 = 16 ∧ az 16 y9 2 = 77 ∧ az 16 y9 3 = 110 ∧ az 16 y9 4 = 48) ∧
    gp 16 y9 = true :=
  let h := mBL (n := 16) (ts := y9) (bt := au) (k := fun _ _ _ => true) rfl; ⟨h.1, h.2.1, h.2.2.1⟩
private lemma z15 : fm 15 ah ak = true ∧
    (az 15 ah 1 = 15 ∧ az 15 ah 2 = 75 ∧ az 15 ah 3 = 109 ∧ az 15 ah 4 = 48) ∧
    gp 15 ah = true ∧ kh (qx 15 ah (q2 15 · == 1)) (qx 15 ah (q2 15 · == 2))
      (qx 15 ah (q2 15 · == 3)) = true :=
  mBL (n := 15) (ts := ah) (bt := ak) (k := kh) rfl
private lemma wj : boundaryFacets 3 parentBall16 = q1 16 au := fo parentBall16 y9 au jj xx z16.1
private lemma o2 : boundaryFacets 3 counterexampleBall15 = q1 15 ak :=
  fo counterexampleBall15 ah ak x7 j3 z15.1
private def gj (st : List ℕ × List ℕ) (op : Bool × ℕ × ℕ × ℕ × ℕ) : List ℕ × List ℕ :=
  let (ts, fs) := st; let (two, a, b, c, v) := op
  if two then (m4 a b c v :: ts, m3 a c v :: m3 b c v :: (fs.erase (m3 a b c)).erase (m3 a b v))
  else (m4 a b c v :: ts, m3 a b v :: m3 a c v :: m3 b c v :: fs.erase (m3 a b c))
private def gf (st : List ℕ × List ℕ) (op : Bool × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (ts, fs) := st; let (two, a, b, c, v) := op
  (a < 16) && (b < 16) && (c < 16) && (v < 16) &&
  (a != b) && (a != c) && (a != v) && (b != c) && (b != v) && (c != v) && (m3 a b c ∈ fs) &&
  if two then (m3 a b v ∈ fs) &&
    ((fs.erase (m3 a b c)).erase (m3 a b v)).all (!q5 (m2 a b) ·) && !(ts.any (q5 (m2 c v) ·))
  else !(ts.any (q5 (m1 v) ·))
private def gg (ops : List (Bool × ℕ × ℕ × ℕ × ℕ)) (st : List ℕ × List ℕ) : Bool :=
  match ops with
  | [] => (st.1.all y9.contains && y9.all st.1.contains) &&
      (st.2.all au.contains && au.all st.2.contains)
  | op :: ops => gf st op && match gj st op with | (a, b) => wL (fun f => gg ops (a, f)) b []
private lemma n8 {x y z : Fin 16} : ({x, y} : Finset (Fin 16)) ⊆ {x, y, z} := fun _ hu =>
  (mem_insert.mp hu).elim (· ▸ mem_insert_self _ _) fun h =>
    mem_singleton.mp h ▸ mem_insert_of_mem (mem_insert_self _ _)
private lemma gh {x y z w : Fin 16} : ({x, y, z} : Finset (Fin 16)) ⊆ {x, y, z, w} :=
  fun _ hu => (mem_insert.mp hu).elim (· ▸ mem_insert_self _ _) fun h => mem_insert_of_mem (n8 h)
private lemma ju {x y z w : Fin 16} : ({x, y, w} : Finset (Fin 16)) ⊆ {x, y, z, w} :=
  fun _ hu => (mem_insert.mp hu).elim (· ▸ mem_insert_self _ _) fun h =>
    (mem_insert.mp h).elim (· ▸ mem_insert_of_mem (mem_insert_self _ _)) fun g =>
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem g))
private lemma gx {x y z u : Fin 16} (h1 : u ≠ x) (h2 : u ≠ y) (h3 : u ≠ z) {p q : ℕ}
    (hp : u ∈ q8 16 p) (hq : q8 16 q = {x, y, z}) : p ≠ q := fun e => by
  have : u ∈ ({x, y, z} : Finset (Fin 16)) := hq ▸ e ▸ hp; simp [h1, h2, h3] at this
private lemma jv (ops : List (Bool × ℕ × ℕ × ℕ × ℕ)) (st : List ℕ × List ℕ)
    (hts : ∀ t ∈ st.1, t < 2 ^ 16) (hfs : ∀ f ∈ st.2, f < 2 ^ 16) (hnd : st.2.Nodup)
    (hF3 : ∀ t ∈ q1 16 st.2, t.card = 3)
    (hsh : IsShellableFaces 3 (q9 (q1 16 st.1)))
    (hco : IsConstructibleFaces 3 (q9 (q1 16 st.1)))
    (hbd : v7 (q9 (q1 16 st.1)) (q1 16 st.2))
    (hok : gg ops st = true) :
    IsShellableFaces 3 (q9 (q1 16 y9)) ∧ IsConstructibleFaces 3 (q9 (q1 16 y9)) ∧
    v7 (q9 (q1 16 y9)) (q1 16 au) := by
  induction ops generalizing st with
  | nil =>
    obtain ⟨h1, h2⟩ := bQ hok
    rw [sy h1] at hsh hco hbd; rw [sy h2] at hbd; exact ⟨hsh, hco, hbd⟩
  | cons op ops ih =>
    obtain ⟨two, a, b, c, v⟩ := op; obtain ⟨ts, fs⟩ := st
    have ⟨h1, h2⟩ := bQ hok; dsimp only at h2; rw [a0] at h2
    unfold gf at h1; dsimp only at h1 hts hfs hnd hF3 hsh hco hbd
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
    rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hv⟩, ab⟩, ac⟩, av⟩, bc⟩, bv⟩, cv⟩, htw⟩, hbr⟩
    let fa : Fin 16 := ⟨a, ha⟩; let fb : Fin 16 := ⟨b, hb⟩
    let fc : Fin 16 := ⟨c, hc⟩; let fv : Fin 16 := ⟨v, hv⟩
    have ne : fa ≠ fb ∧ fa ≠ fc ∧ fa ≠ fv ∧ fb ≠ fc ∧ fb ≠ fv ∧ fc ≠ fv := by
      simp [fa, fb, fc, fv, Fin.ext_iff, ab, ac, av, bc, bv, cv]
    have m3l : ∀ {x y z}, x < 16 → y < 16 → z < 16 → m3 x y z < 2 ^ 16 := fun hx hy hz =>
      Nat.or_lt_two_pow (Nat.or_lt_two_pow (u9 hx) (u9 hy)) (u9 hz)
    have hsl : m4 a b c v < 2 ^ 16 := Nat.or_lt_two_pow (m3l ha hb hc) (u9 hv)
    have hse := cc fa fb fc fv; have htwe := v8 fa fb fc
    have htze := v8 fa fb fv; have e1 := v8 fa fc fv; have e2 := v8 fb fc fv
    have c3 : ∀ {x y z : Fin 16}, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset _).card = 3 :=
      fun x1 x2 x3 => by simp [x1, x2, x3]
    have hs4 : ({fa, fb, fc, fv} : Finset (Fin 16)).card = 4 := by
      simp [ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2.1, ne.2.2.2.2.2]
    have w3 := c3 ne.1 ne.2.1 ne.2.2.2.1; have z3 := c3 ne.1 ne.2.2.1 ne.2.2.2.2.1
    have hts' : ∀ t ∈ m4 a b c v :: ts, t < 2 ^ 16 :=
      fun t ht => (List.mem_cons.mp ht).elim (· ▸ hsl) (hts t)
    have hcons : q9 (q1 16 (m4 a b c v :: ts)) =
        q9 (q1 16 ts) ∪ ({fa, fb, fc, fv} : Finset _).powerset.erase ∅ := by
      rw [← hse]; ext s; simp only [q9, z4, List.mem_cons, mem_biUnion,
        mem_union, mem_erase, mem_powerset]
      exact ⟨fun ⟨_, ⟨m, hm, e⟩, h⟩ => hm.elim (fun q => .inr (by subst q; rwa [e]))
          fun q => .inl ⟨_, ⟨m, q, e⟩, h⟩,
        fun h => h.elim (fun ⟨_, ⟨m, hm, e⟩, g⟩ => ⟨_, ⟨m, .inr hm, e⟩, g⟩)
          fun g => ⟨_, ⟨_, .inl rfl, rfl⟩, g⟩⟩
    have hmc : ∀ m f, q1 16 (m :: f) = insert (q8 16 m) (q1 16 f) := fun m f => by
      simp [q1]
    have hfsC {m : ℕ} (hm : m ∈ fs) {r : Finset (Fin 16)} (rn : r.Nonempty) (hr : r ⊆ q8 16 m) :
        r ∈ q9 (q1 16 ts) :=
      hbd.2.1 _ ⟨_, z4.mpr ⟨m, hm, rfl⟩, rn, hr⟩
    have hnany {m : ℕ} (hm : m < 2 ^ 16) (hn : ts.any (q5 m ·) = false) {r : Finset (Fin 16)}
        (hsub : q8 16 m ⊆ r) (hrc : r ∈ q9 (q1 16 ts)) : False := by
      simp only [q9, z4, mem_biUnion, mem_erase, mem_powerset] at hrc
      obtain ⟨_, ⟨t, ht, rfl⟩, _, hrt⟩ := hrc
      exact Bool.false_ne_true (hn ▸ List.any_eq_true.mpr ⟨t, ht, (u5 hm).mpr (hsub.trans hrt)⟩)
    have hnoF : ∀ {q : Finset (Fin 16)} {m}, q.Nonempty → q ∉ q9 (q1 16 ts) →
        m ∈ fs → ¬ q ⊆ q8 16 m := fun hqn hq hm hqm => hq (hfsC hm hqn hqm)
    cases two with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hbr
      have hvn : ({fv} : Finset _) ∉ q9 (q1 16 ts) :=
        hnany (u9 hv) hbr ((r8 fv).trans_subset Subset.rfl)
      have hint : q9 (q1 16 ts) ∩ ({fa, fb, fc, fv} : Finset _).powerset.erase ∅ =
          ({fa, fb, fc} : Finset _).powerset.erase ∅ := by
        ext r; simp only [mem_inter, mem_erase, mem_powerset, ← nonempty_iff_ne_empty]
        refine ⟨fun ⟨rc, rn, rs⟩ => ⟨rn, fun x hx => ?_⟩,
          fun ⟨rn, rt⟩ => ⟨hfsC htw rn (htwe.symm ▸ rt), rn, rt.trans gh⟩⟩
        rcases by simpa only [mem_insert, mem_singleton] using rs hx with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact (hnany (u9 hv) hbr ((r8 fv).symm ▸ singleton_subset_iff.mpr hx) rc).elim
      set fs' := m3 a b v :: m3 a c v :: m3 b c v :: fs.erase (m3 a b c)
      have hFe : q1 16 fs' = insert {fa, fb, fv} (insert {fa, fc, fv}
          (insert {fb, fc, fv} ((q1 16 fs).erase {fa, fb, fc}))) := by
        rw [hmc, hmc, hmc, htze, e1, e2, ← n4 fs _ hnd hfs (m3l ha hb hc), htwe]
      have hn : ∀ {m}, fv ∈ q8 16 m → m ∉ fs.erase (m3 a b c) := fun hvm hm =>
        hnoF (singleton_nonempty fv) hvn (eQ hm) (singleton_subset_iff.mpr hvm)
      exact ih (m4 a b c v :: ts, fs') hts'
        (fun f hf => by rcases by simpa [fs'] using hf with rfl | rfl | rfl | h;
                        exacts [m3l ha hb hv, m3l ha hc hv, m3l hb hc hv,
                          hfs f (eQ h)])
        (by simp only [fs', List.nodup_cons, List.mem_cons, not_or]
            exact ⟨⟨gx ne.1.symm ne.2.2.2.1 ne.2.2.2.2.1 (htze.symm ▸ by simp) e1,
              gx ne.1 ne.2.1 ne.2.2.1 (htze.symm ▸ by simp) e2, hn (htze.symm ▸ by simp)⟩,
              ⟨gx ne.1 ne.2.1 ne.2.2.1 (e1.symm ▸ by simp) e2, hn (e1.symm ▸ by simp)⟩,
              hn (e2.symm ▸ by simp), hnd.erase _⟩)
        (fun t ht => by rcases by simpa [hFe] using ht with rfl | rfl | rfl | ⟨_, h⟩;
                        exacts [z3, c3 ne.2.1 ne.2.2.1 ne.2.2.2.2.2,
                          c3 ne.2.2.2.1 ne.2.2.2.2.1 ne.2.2.2.2.2, hF3 t h])
        (hcons.symm ▸ .add_succ _ hsh hs4 (hint ▸ .simplex _ w3))
        (hcons.symm ▸ .union hco (.simplex _ hs4) (hint ▸ .simplex _ w3))
        (by dsimp only; rw [hcons, hFe]; exact eo hbd hF3 ne.1 ne.2.1 ne.2.2.1
              ne.2.2.2.1 ne.2.2.2.2.1 ne.2.2.2.2.2 (htwe ▸ z4.mpr ⟨_, htw, rfl⟩) hint) h2
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.not_eq_true'] at hbr
      rcases hbr with ⟨⟨htz, hnab⟩, him⟩
      have hmcv : m2 c v < 2 ^ 16 := Nat.or_lt_two_pow (u9 hc) (u9 hv)
      have hcvn : ({fc, fv} : Finset _) ∉ q9 (q1 16 ts) :=
        hnany hmcv him ((f3 fc fv).trans_subset Subset.rfl)
      have hint : q9 (q1 16 ts) ∩ ({fa, fb, fc, fv} : Finset _).powerset.erase ∅ =
          ({fa, fb, fc} : Finset _).powerset.erase ∅ ∪
            ({fa, fb, fv} : Finset _).powerset.erase ∅ := by
        ext r; simp only [mem_inter, mem_union, mem_erase, mem_powerset, ← nonempty_iff_ne_empty]
        refine ⟨fun ⟨rc, rn, rs⟩ => ?_, fun h => h.elim
          (fun ⟨rn, g⟩ => ⟨hfsC htw rn (htwe.symm ▸ g), rn, g.trans gh⟩)
          (fun ⟨rn, g⟩ => ⟨hfsC htz rn (htze.symm ▸ g), rn, g.trans ju⟩)⟩
        by_cases hfv : fv ∈ r
        · refine .inr ⟨rn, fun x hx => ?_⟩
          rcases by simpa only [mem_insert, mem_singleton] using rs hx with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact (hnany hmcv him ((f3 fc fv).symm ▸
              insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hfv⟩) rc).elim
          · simp
        · refine .inl ⟨rn, fun x hx => ?_⟩
          rcases by simpa only [mem_insert, mem_singleton] using rs hx with rfl | rfl | rfl | rfl
          exacts [by simp, by simp, by simp, (hfv hx).elim]
      have h2i : (({fa, fb, fc} : Finset _).powerset.erase ∅) ∩
          (({fa, fb, fv} : Finset _).powerset.erase ∅) = ({fa, fb} : Finset _).powerset.erase ∅ :=
        by ext r; simp only [mem_inter, mem_erase, mem_powerset]
           refine ⟨fun ⟨⟨rn, g1⟩, _, g2⟩ => ⟨rn, fun x hx => ?_⟩,
             fun ⟨rn, g⟩ => ⟨⟨rn, g.trans n8⟩, rn, g.trans n8⟩⟩
           rcases by simpa using g1 hx with rfl | rfl | rfl
           · simp
           · simp
           · have := g2 hx; simp [ne.2.1.symm, ne.2.2.2.1.symm, ne.2.2.2.2.2] at this
      set er := (fs.erase (m3 a b c)).erase (m3 a b v)
      set fs' := m3 a c v :: m3 b c v :: er
      have her2 : q1 16 er = ((q1 16 fs).erase {fa, fb, fc}).erase {fa, fb, fv} := by
        rw [← n4 _ _ (hnd.erase _) (fun _ h => hfs _ (eQ h))
          (m3l ha hb hv), ← n4 _ _ hnd hfs (m3l ha hb hc), htwe, htze]
      have hFe : q1 16 fs' = insert {fa, fc, fv} (insert {fb, fc, fv}
          (((q1 16 fs).erase {fa, fb, fc}).erase {fa, fb, fv})) := by
        rw [hmc, hmc, e1, e2, her2]
      have hn : ∀ {m}, ({fc, fv} : Finset _) ⊆ q8 16 m → m ∉ er := fun hs hm =>
        hnoF (insert_nonempty _ _) hcvn (eQ (eQ hm)) hs
      exact ih (m4 a b c v :: ts, fs') hts'
        (fun f hf => by rcases by simpa [fs'] using hf with rfl | rfl | h;
                        exacts [m3l ha hc hv, m3l hb hc hv,
                          hfs f (eQ (eQ h))])
        (by simp only [fs', List.nodup_cons, List.mem_cons, not_or]
            exact ⟨⟨gx ne.1 ne.2.1 ne.2.2.1 (e1.symm ▸ by simp) e2,
              hn (e1.symm ▸ subset_insert _ _)⟩,
              hn (e2.symm ▸ subset_insert _ _), (hnd.erase _).erase _⟩)
        (fun t ht => by rcases by simpa [hFe] using ht with rfl | rfl | ⟨_, _, h⟩;
                        exacts [c3 ne.2.1 ne.2.2.1 ne.2.2.2.2.2,
                          c3 ne.2.2.2.1 ne.2.2.2.2.1 ne.2.2.2.2.2, hF3 t h])
        (hcons.symm ▸ .add_succ _ hsh hs4
          (hint ▸ .add_succ _ (.simplex _ w3) z3 (h2i ▸ .simplex _ (card_pair ne.1))))
        (hcons.symm ▸ .union hco (.simplex _ hs4)
          (hint ▸ .union (.simplex _ w3) (.simplex _ z3) (h2i ▸ .simplex _ (card_pair ne.1))))
        (by dsimp only; rw [hcons, hFe]; exact i4 hbd ne.1 ne.2.1 ne.2.2.1
              ne.2.2.2.1 ne.2.2.2.2.1 ne.2.2.2.2.2 (htwe ▸ z4.mpr ⟨_, htw, rfl⟩)
              (htze ▸ z4.mpr ⟨_, htz, rfl⟩) hint fun t ht hs => by
                obtain ⟨f, hf, rfl⟩ := z4.mp (her2.symm ▸ ht); have h0 := hnab f hf
                have hs' : q8 16 (m2 a b) ⊆ q8 16 f := (f3 fa fb).symm ▸ hs
                exact Bool.false_ne_true (h0.symm.trans
                  ((u5 (Nat.or_lt_two_pow (u9 ha) (u9 hb))).mpr hs'))) h2
private lemma px : IsShellable 3 parentBall16 ∧
    IsConstructible 3 parentBall16 ∧ v7 parentBall16.faces (boundaryFacets 3 parentBall16) := by
  let iT : List ℕ := [m4 0 3 4 10]
  let iF : List ℕ := [m3 3 4 10, m3 0 4 10, m3 0 3 10, m3 0 3 4]
  have hcl0 : q9 (q1 16 iT) = ({(0 : Fin 16), 3, 4, 10} : Finset _).powerset.erase ∅ :=
    by rw [show q1 16 iT = {{(0 : Fin 16), 3, 4, 10}} by
         simpa [iT, q1] using cc (0 : Fin 16) 3 4 10]; simp [q9]
  have hfe : q1 16 iF = {{(3 : Fin 16), 4, 10}, {0, 4, 10}, {0, 3, 10}, {0, 3, 4}} := by
    simp only [iF, q1, List.map, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [show q8 16 (m3 3 4 10) = {3, 4, 10} from v8 3 4 10,
      show q8 16 (m3 0 4 10) = {0, 4, 10} from v8 0 4 10,
      show q8 16 (m3 0 3 10) = {0, 3, 10} from v8 0 3 10,
      show q8 16 (m3 0 3 4) = {0, 3, 4} from v8 0 3 4]
  have hr := jv s8 (iT, iF) (by decide) (by decide) (by decide)
    (fun t ht => by rcases by simpa [hfe] using ht with rfl | rfl | rfl | rfl <;> decide)
    (hcl0 ▸ .simplex _ (by decide)) (hcl0 ▸ .simplex _ (by decide))
    (by dsimp only; rw [hcl0, hfe]; exact i3 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)) rfl
  rwa [← xx, ← wj] at hr

/-- `counterexampleBall15` is a type-(ii) gluing of `parentBall16` (`15 ↦ 2`). -/
theorem parentBall16_counterexampleBall15_typeIIGluing :
    IsTypeIIGluing parentBall16 counterexampleBall15 typeIIQuot 3 4 2 15 := by
  have q16 := xx; have b16 := wj; have q15 := j3
  generalize parentBall16 = P at q16 b16 ⊢; generalize counterexampleBall15 = K at q15 ⊢
  have hc0 : (List.range 16).all (fun v => !(y9.any (q5 (m2 v 2) ·) &&
      y9.any (q5 (m2 v 15) ·)) || (v == 3) || (v == 4)) = true := rfl
  have hm2 : ∀ u w : Fin 16, ({u, w} : Finset (Fin 16)) ∈ P.faces →
      y9.any (q5 (m2 u.1 w.1) ·) = true := fun u w hs => by
    rw [q16] at hs; obtain ⟨_, ht, hp⟩ := mem_biUnion.mp hs
    obtain ⟨t, htm, rfl⟩ := z4.mp ht
    exact List.any_eq_true.mpr ⟨t, htm, (u5 (Nat.or_lt_two_pow (u9 u.2) (u9 w.2))).mpr
      ((f3 u w).symm ▸ mem_powerset.mp (mem_erase.mp hp).2)⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    b16 ▸ v8 (3 : Fin 16) 4 2 ▸ z4.mpr ⟨_, by decide, rfl⟩,
    b16 ▸ v8 (3 : Fin 16) 4 15 ▸ z4.mpr ⟨_, by decide, rfl⟩,
    fun h => absurd (hm2 2 15 h) (by decide), fun v v1 v2 => ?_, by decide, fun u w e => ?_, ?_⟩
  · have hv := aQ hc0 v.1 (List.mem_range.mpr v.2)
    have h1 : y9.any (q5 (m2 v.1 2) ·) = true := hm2 v 2 v1
    have h2 : y9.any (q5 (m2 v.1 15) ·) = true := hm2 v 15 v2
    simp only [h1, h2, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      beq_iff_eq] at hv
    exact hv.elim (fun h => .inl (Fin.ext h)) fun h => .inr (Fin.ext h)
  · simp only [typeIIQuot] at e; by_cases hu : u.1 < 15 <;> by_cases hw : w.1 < 15
    · exact .inl (Fin.ext (by simpa [hu, hw, Fin.ext_iff] using e))
    · exact .inr (.inl ⟨Fin.ext (by simpa [hu, hw, Fin.ext_iff] using e), Fin.ext (by omega)⟩)
    · exact .inr (.inr ⟨Fin.ext (by omega), Fin.ext (by simpa [hu, hw, Fin.ext_iff] using e.symm)⟩)
    · exact .inl (Fin.ext (by omega))
  · have hq : y9.map oj = ah := rfl
    have htop : (q1 16 y9).image (·.image typeIIQuot) = q1 15 ah := by
      rw [← hq]; ext s; simp [z4, gc]
    rw [q16, q15, ← htop]; ext s
    simp only [q9, mem_biUnion, mem_image, mem_erase, mem_powerset, ← nonempty_iff_ne_empty]
    refine ⟨fun ⟨_, ⟨r, hr, rfl⟩, ⟨y, hy⟩, hs⟩ => ?_,
      fun ⟨q, ⟨r, hr, qn, qr⟩, e⟩ => ⟨_, ⟨r, hr, rfl⟩, e ▸ qn.image _, e ▸ image_subset_image qr⟩⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hs hy)
    exact ⟨r.filter (typeIIQuot · ∈ s), ⟨r, hr, ⟨i, gQ ⟨hi, hy⟩⟩, filter_subset _ _⟩,
      sQ (fun _ hz => let ⟨_, hj, e⟩ := mem_image.mp hz; e ▸ (fQ hj).2)
        fun _ hz => let ⟨j, hj, e⟩ := mem_image.mp (hs hz)
          e ▸ mem_image_of_mem _ (gQ ⟨hj, e ▸ hz⟩)⟩
private def ay : List ℕ := (au.erase (m3 3 4 2)).erase (m3 3 4 15)
private def nj (p q r : ℤ × ℤ) : ℤ :=
  Int.sub (Int.mul (Int.sub q.1 p.1) (Int.sub r.2 p.2))
    (Int.mul (Int.sub q.2 p.2) (Int.sub r.1 p.1))
private def fZ (z : ℤ) (k : ℤ → Bool) : Bool :=
  match z with
  | .ofNat 0 => k 0 | .ofNat (n + 1) => k (.ofNat (n + 1)) | .negSucc n => k (.negSucc n)
private lemma fZ0 (z : ℤ) (k : ℤ → Bool) : fZ z k = k z := by rcases z with (_ | _) | _ <;> rfl
private def cL (p q : ℤ) (r : Bool) : Bool :=
  match Int.sub q p with | .ofNat 0 => r | .ofNat (_ + 1) => true | .negSucc _ => false
private def dP (nx ny : ℤ) (p : ℤ × ℤ) : ℤ := Int.add (Int.mul nx p.1) (Int.mul ny p.2)
private def n6 (am bm : ℕ) (a b : List (Fin 16)) (nx ny c : ℤ) : Bool :=
  fZ nx fun nx => fZ ny fun ny => fZ c fun c =>
  b.all (fun v => cL (dP nx ny (x4 v)) c (Nat.testBit am v.1)) &&
  a.all (fun v => cL c (dP nx ny (x4 v)) (Nat.testBit bm v.1))
private def r9 (am bm : ℕ) (a b : List (Fin 16)) : Bool :=
  fZ (a.foldl (fun m v => if cL (x4 v).1 m false then (x4 v).1 else m) 16) fun mx =>
  fZ (a.foldl (fun m v => if cL (x4 v).2 m false then (x4 v).2 else m) 16) fun my =>
  n6 am bm a b 2 0 (Int.sub (Int.mul 2 mx) 1) || n6 am bm a b 0 2 (Int.sub (Int.mul 2 my) 1) ||
  n6 am bm a b 1 0 mx || n6 am bm a b 0 1 my
private def p1 (am bm : ℕ) (a b : List (Fin 16)) : Bool :=
  a.any fun u => a.any fun v => !(Nat.beq u.1 v.1) && match x4 u, x4 v with
  | (ux, uy), (vx, vy) => fZ (Int.sub vx ux) fun dx => fZ (Int.sub vy uy) fun dy =>
    fZ (Int.sub (Int.mul dx uy) (Int.mul dy ux)) fun c =>
    n6 am bm a b (Int.neg dy) dx c ||
    n6 am bm a b (Int.mul (-2) dy) (Int.mul 2 dx) (Int.sub (Int.mul 2 c) 1)
private def p2 (am bm : ℕ) (a b : List (Fin 16)) : Bool :=
  a.any fun u => a.any fun v => !(Nat.beq u.1 v.1) && match x4 u, x4 v with
  | (ux, uy), (vx, vy) => fZ (Int.sub vx ux) fun dx => fZ (Int.sub vy uy) fun dy =>
    fZ (Int.sub dx (Int.mul 256 dy)) fun x1 => fZ (Int.add (Int.mul 256 dx) dy) fun y1 =>
    n6 am bm a b x1 y1 (dP x1 y1 (ux, uy)) ||
    fZ (Int.sub (Int.mul (-256) dy) dx) fun x2 => fZ (Int.sub (Int.mul 256 dx) dy) fun y2 =>
    n6 am bm a b x2 y2 (dP x2 y2 (vx, vy))
private def s7 (am bm : ℕ) (a b : List (Fin 16)) : Bool :=
  r9 am bm a b || r9 bm am b a || p1 am bm a b || p1 bm am b a || p2 am bm a b || p2 bm am b a
private def fF : List (Fin 16) → List (Fin 16) → List (Fin 16)
  | [], ac => ac.reverse
  | ⟨0, h⟩ :: xs, ac => fF xs (⟨0, h⟩ :: ac)
  | ⟨u + 1, h⟩ :: xs, ac => fF xs (⟨u + 1, h⟩ :: ac)
private def fD : List ℕ → List (ℕ × List (Fin 16)) → List (ℕ × List (Fin 16))
  | [], ac => ac.reverse
  | 0 :: ts, ac => fD ts ((0, match fF (x9 16 0) [] with | [] => [] | a :: b => a :: b) :: ac)
  | (u + 1) :: ts, ac =>
    fD ts ((u + 1, match fF (x9 16 (u + 1)) [] with | [] => [] | a :: b => a :: b) :: ac)
private def wD (k : List (ℕ × List (Fin 16)) → Bool) (l : List ℕ) (_ : List Unit) : Bool :=
  match fD l [] with | [] => k [] | h :: t => k (h :: t)
private lemma ka (k : List (ℕ × List (Fin 16)) → Bool) (l : List ℕ) :
    wD k l [] = k (l.map fun t => (t, x9 16 t)) := by
  have hf (s : List (Fin 16)) : (match fF s [] with | [] => [] | a :: b => a :: b) = s := by
    have e : ∀ r a, fF r a = a.reverse ++ r := fun r => by
      induction r with
      | nil => simp [fF]
      | cons x xs ih => intro a; rcases x with ⟨_ | _, _⟩ <;> simp [fF, ih]
    rw [e s [], List.reverse_nil, List.nil_append]; cases s <;> rfl
  have hd : ∀ s a, fD s a = a.reverse ++ s.map fun t => (t, x9 16 t) := fun s => by
    induction s with
    | nil => simp [fD]
    | cons t ts ih => intro a; cases t <;> simp [fD, hf, ih]
  unfold wD; rw [hd l [], List.reverse_nil, List.nil_append]; cases l <;> rfl
private def gi : Bool :=
  let l1 (p : ℤ × ℤ) : ℕ := Nat.add p.1.natAbs p.2.natAbs
  wD (fun dV =>
  dV.all (fun p => let t := p.1; let vs := p.2
    !q5 (m2 3 4) t && vs.all (fun v => wN (l1 (x4 v)) fun lv => Nat.ble lv 16 &&
      (!(Nat.beq lv 16) || Nat.beq v.1 3 || Nat.beq v.1 4 || Nat.beq v.1 2 || Nat.beq v.1 15)) &&
    vs.all fun u => match x4 u with
    | (ux, uy) => vs.all fun v => Nat.beq u.1 v.1 || match x4 v with
      | (vx, vy) => vs.all fun w => Nat.beq u.1 w.1 || Nat.beq v.1 w.1 ||
        fZ (nj (ux, uy) (vx, vy) (x4 w)) fun d => (cL d 0 false || cL 0 d false) &&
          ((Nat.beq (l1 (ux, uy)) 16 && Nat.beq (l1 (vx, vy)) 16 &&
            cL 0 (Int.mul ux vx) true && cL 0 (Int.mul uy vy) true) ||
            dV.any fun q => Nat.testBit q.1 u.1 && Nat.testBit q.1 v.1 && q.2.any fun x =>
              !(Nat.beq x.1 u.1) && !(Nat.beq x.1 v.1) &&
                cL (Int.mul d (nj (ux, uy) (vx, vy) (x4 x))) 0 false)) &&
  dV.all fun p => dV.all fun q => Nat.ble q.1 p.1 || s7 p.1 q.1 p.2 q.2) ay []
private lemma gl :
    v7 counterexampleBall15.faces (boundaryFacets 3 counterexampleBall15) := by
  have b16 := wj; have q15 := j3; have b15 := o2
  have hgl := parentBall16_counterexampleBall15_typeIIGluing; have hp2 := px.2.2
  generalize parentBall16 = K16 at b16 hgl hp2
  generalize counterexampleBall15 = K15 at q15 b15 hgl ⊢
  let P : Fin 16 → ℝ × ℝ := fun v => ((x4 v).1 / 16, (x4 v).2 / 16)
  have hd : ((boundaryFacets 3 K16).erase {3, 4, 2}).erase {3, 4, 15} = q1 16 ay := by
    have e1 : ({3, 4, 2} : Finset (Fin 16)) = q8 16 (m3 3 4 2) := (v8 3 4 2).symm
    have e2 : ({3, 4, 15} : Finset (Fin 16)) = q8 16 (m3 3 4 15) := (v8 3 4 15).symm
    rw [b16, ay, e1, e2, n4 _ _ yy.1 yy.2.1 (by decide),
      n4 _ _ (yy.1.erase _) (fun _ h => yy.2.1 _ (eQ h)) (by decide)]
  have hq : (((boundaryFacets 3 K16).erase {3, 4, 2}).erase {3, 4, 15}).image
      (·.image typeIIQuot) = boundaryFacets 3 K15 := by
    rw [hd, b15, ← sy (a := ay.map oj) (b := ak) rfl]
    ext s; simp [z4, gc]
  have hmD : ∀ {t}, t ∈ ((boundaryFacets 3 K16).erase {3, 4, 2}).erase {3, 4, 15} →
      ∃ m ∈ ay, q8 16 m = t := fun ht => z4.mp (hd ▸ ht)
  have hl1 : ∀ v, |(P v).1| + |(P v).2| =
      (((x4 v).1.natAbs + (x4 v).2.natAbs : ℕ) : ℝ) / 16 := fun v => by
    simp only [P, abs_div, show |(16 : ℝ)| = 16 by norm_num, ← add_div, Nat.cast_add,
      Nat.cast_natAbs, Int.cast_abs]
  have hde : ∀ u v w, q6 (P u) (P v) (P w) = (nj (x4 u) (x4 v) (x4 w) : ℝ) / 256 := fun u v w => by
    have e (p q r : ℤ × ℤ) : nj p q r = (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := rfl
    simp only [q6, e, P]; push_cast; ring
  have hcL {p q : ℤ} {r : Bool} : cL p q r = true ↔ p ≤ q ∧ (p < q ∨ r = true) := by
    unfold cL; have e : Int.sub q p = q - p := rfl
    rcases h : Int.sub q p with (_ | _) | _ <;> rw [e] at h
    · have : p = q := by rw [Int.ofNat_eq_natCast] at h; omega
      subst this; simp
    · have : p < q := by rw [Int.ofNat_eq_natCast] at h; omega
      exact ⟨fun _ => ⟨this.le, .inl this⟩, fun _ => rfl⟩
    · have : q < p := by rw [Int.negSucc_eq] at h; omega
      simp [this.not_ge]
  have htv : gi = true := rfl; unfold gi at htv
  simp only [ka, fZ0, a9, nQ, Nat.ble_eq, Bool.and_eq_true, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at htv
  obtain ⟨ht1, ht2⟩ := htv; rw [← hq]
  let Sp (a b : ℕ) : Prop := ∃ rx ry rc : ℝ, (∀ z ∈ q8 16 a, rc ≤ rx * (P z).1 + ry * (P z).2 ∧
      (z ∉ q8 16 b → rc < rx * (P z).1 + ry * (P z).2)) ∧
    (∀ z ∈ q8 16 b, rx * (P z).1 + ry * (P z).2 ≤ rc ∧
      (z ∉ q8 16 a → rx * (P z).1 + ry * (P z).2 < rc))
  have hsc {a b : ℕ} {nx ny c : ℤ} (hc : n6 a b (x9 16 a) (x9 16 b) nx ny c = true) : Sp a b := by
    have ed (p : ℤ × ℤ) : dP nx ny p = nx * p.1 + ny * p.2 := rfl
    simp only [n6, fZ0, ed, hcL, Bool.and_eq_true, List.all_eq_true, u7, ← k5] at hc
    have hv : ∀ z, (nx : ℝ) * (P z).1 + ny * (P z).2 =
        ((nx * (x4 z).1 + ny * (x4 z).2 : ℤ) : ℝ) / 16 := fun z => by
      simp only [P]; push_cast; ring
    exact ⟨nx, ny, (c : ℝ) / 16,
      fun z hz => by
        rw [hv]; exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (hc.2 z hz).1)
        (by norm_num), fun hn => div_lt_div_of_pos_right
          (by exact_mod_cast (hc.2 z hz).2.resolve_right hn) (by norm_num)⟩,
      fun z hz => by
        rw [hv]; exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (hc.1 z hz).1)
        (by norm_num), fun hn => div_lt_div_of_pos_right
          (by exact_mod_cast (hc.1 z hz).2.resolve_right hn) (by norm_num)⟩⟩
  have hfl {a b : ℕ} (q : Sp b a) : Sp a b :=
    let ⟨rx, ry, rc, g2, g1⟩ := q
    ⟨-rx, -ry, -rc, fun z hz => ⟨by linarith [(g1 z hz).1], fun hn => by linarith [(g1 z hz).2 hn]⟩,
      fun z hz => ⟨by linarith [(g2 z hz).1], fun hn => by linarith [(g2 z hz).2 hn]⟩⟩
  have hsp {a b : ℕ} (hs : s7 a b (x9 16 a) (x9 16 b) = true) : Sp a b := by
    have hr' {x y : ℕ} (g : r9 x y (x9 16 x) (x9 16 y) = true) : Sp x y := by
      simp only [r9, fZ0, Bool.or_eq_true] at g
      rcases g with ((k | k) | k) | k <;> exact hsc k
    have hp1 {x y : ℕ} (g : p1 x y (x9 16 x) (x9 16 y) = true) : Sp x y := by
      simp only [p1, fZ0, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at g
      rcases g with ⟨_, _, _, _, _, k | k⟩ <;> exact hsc k
    have hp2 {x y : ℕ} (g : p2 x y (x9 16 x) (x9 16 y) = true) : Sp x y := by
      simp only [p2, fZ0, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at g
      rcases g with ⟨_, _, _, _, _, k | k⟩ <;> exact hsc k
    rcases by simpa only [s7, Bool.or_eq_true] using hs with ((((h | h) | h) | h) | h) | h
    exacts [hr' h, hfl (hr' h), hp1 h, hfl (hp1 h), hp2 h, hfl (hp2 h)]
  have htr {m : ℕ} (hm : m ∈ ay) {u v w : Fin 16} (hu : u ∈ q8 16 m) (hv : v ∈ q8 16 m)
      (hw : w ∈ q8 16 m) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) := by
    have h := aQ (((Bool.or_eq_true _ _).mp
      ((ht1 m hm).2 u (u7.mpr hu) v (u7.mpr hv))).resolve_left
      (by simp [Fin.ext_iff] at uv; simp [uv])) w (u7.mpr hw)
    have h3 : (u.1 == w.1 || v.1 == w.1) = false := by simp [Fin.ext_iff] at uw vw; simp [uw, vw]
    rw [h3, Bool.false_or] at h; exact h
  have em (p q : ℤ) : Int.mul p q = p * q := rfl
  refine jb hgl hp2 hgl.2.2.2.2.2.2.1
    hgl.2.2.2.2.2.2.2.1 P (by simp [P, x4]) (by simp [P, x4]) (by simp [P, x4])
    (by simp [P, x4]) (hd.symm ▸ ⟨_, z4.mpr ⟨8195, List.mem_of_elem_eq_true rfl, rfl⟩⟩)
    (fun _ ht => (fQ (mem_of_mem_erase (mem_of_mem_erase ht))).2.1)
    (fun _ ht v hv => by
      obtain ⟨m, hm, rfl⟩ := hmD ht; rw [hl1]
      exact div_le_one_of_le₀ (Nat.cast_le.mpr ((ht1 m hm).1.2 v (u7.mpr hv)).1) (by norm_num))
    (fun _ ht u hu v hv w hw uv uw vw => by
      obtain ⟨m, hm, rfl⟩ := hmD ht; rw [hde]
      have h := (bQ (htr hm hu hv hw uv uw vw)).1
      refine div_ne_zero (Int.cast_ne_zero.mpr fun e => ?_) (by norm_num)
      rw [e] at h; cases h)
    (fun _ h1 _ h2 hne => by
      obtain ⟨m₁, hm₁, rfl⟩ := hmD h1; obtain ⟨m₂, hm₂, rfl⟩ := hmD h2
      rcases lt_trichotomy m₁ m₂ with lt | rfl | lt
      · exact hsp (((Bool.or_eq_true _ _).mp (ht2 m₁ hm₁ m₂ hm₂)).resolve_left
          (by rw [Nat.ble_eq]; exact lt.not_ge))
      · exact (hne rfl).elim
      · exact hfl (hsp (((Bool.or_eq_true _ _).mp (ht2 m₂ hm₂ m₁ hm₁)).resolve_left
          (by rw [Nat.ble_eq]; exact lt.not_ge))))
    (fun _ ht u hu v hv w hw uv uw vw => by
      obtain ⟨m, hm, rfl⟩ := hmD ht
      have h := (bQ (htr hm hu hv hw uv uw vw)).2
      have el (z : Fin 16) :
          Nat.add (x4 z).1.natAbs (x4 z).2.natAbs = (x4 z).1.natAbs + (x4 z).2.natAbs := rfl
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
        beq_eq_false_iff_ne, hcL, em, el, List.any_eq_true, List.mem_map, ← k5] at h
      rcases h with ⟨⟨⟨e1, e2⟩, e3, _⟩, e4, _⟩ |
        ⟨_, ⟨m', hm', rfl⟩, ⟨hu', hv'⟩, d, hd', ⟨du, dv⟩, _, hneg⟩
      · refine .inl ⟨by rw [hl1, e1]; norm_num, by rw [hl1, e2]; norm_num, ?_, ?_⟩
        · simp only [P, div_mul_div_comm]; exact div_nonneg (by exact_mod_cast e3) (by norm_num)
        · simp only [P, div_mul_div_comm]; exact div_nonneg (by exact_mod_cast e4) (by norm_num)
      · refine .inr ⟨_, hd.symm ▸ z4.mpr ⟨m', hm', rfl⟩, d, u7.mp hd', hu', hv',
          fun e => du (congrArg Fin.val e), fun e => dv (congrArg Fin.val e), ?_⟩
        rw [hde, hde, div_mul_div_comm]
        exact div_neg_of_neg_of_pos (by exact_mod_cast hneg.resolve_right Bool.false_ne_true)
          (by norm_num))
    (fun _ ht hs => by
      obtain ⟨m, hm, rfl⟩ := hmD ht; have h0 := (ht1 m hm).1.1
      have hs' : q8 16 (m2 3 4) ⊆ q8 16 m := (show q8 16 (m2 3 4) = {3, 4} from f3 3 4).symm ▸ hs
      simp [(u5 (by decide)).mpr hs'] at h0)
    (fun _ ht v hv h1 => by
      obtain ⟨m, hm, rfl⟩ := hmD ht; rw [hl1] at h1
      have h16 : Nat.add (x4 v).1.natAbs (x4 v).2.natAbs = 16 := by
        exact_mod_cast (show (((x4 v).1.natAbs + (x4 v).2.natAbs : ℕ) : ℝ) = 16 by linarith)
      have hv2 := ((ht1 m hm).1.2 v (u7.mpr hv)).2
      simp only [h16, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        beq_iff_eq] at hv2
      rcases hv2 with ((h | h) | h) | h
      exacts [by simp [show v = 3 from Fin.ext h], by simp [show v = 4 from Fin.ext h],
        by simp [show v = 2 from Fin.ext h], by simp [show v = 15 from Fin.ext h]])

/-- `counterexampleBall15` is a topological simplicial `3`-ball (`|B_{15,48}| ≃ₜ D³`). -/
theorem counterexampleBall15_isSimplicialBall : IsSimplicialBall 3 counterexampleBall15 :=
  ⟨fu counterexampleBall15 ah (by decide) x7 j3,
   let ⟨_, _, φ, _⟩ := gl
   ⟨(Homeomorph.setCongr (sz counterexampleBall15)).trans φ⟩⟩
private lemma ki {l1 l2 l3 : List ℕ} (h : kh l1 l2 l3 = true) :
    (∃ fe ft, qj l2 (l3.filter (!aj.contains ·)) f0 = some (fe, ft) ∧
      c9 l1 ((v9 15 ak).filter (q2 15 · == 1)) = true ∧
      c9 fe ((v9 15 ak).filter (q2 15 · == 2)) = true ∧
      c9 ft ((v9 15 ak).filter (q2 15 · == 3)) = true) ∧
    az 15 ak 1 = 15 ∧ az 15 ak 2 = 39 ∧ az 15 ak 3 = 26 := by
  unfold kh at h; rw [bKL] at h
  rcases hr : qj l2 (l3.filter (!aj.contains ·)) f0 with _ | ⟨fe, ft⟩ <;> rw [hr] at h
  · cases h
  · simp only [List.reverse_nil, List.nil_append, Bool.and_eq_true, nQ, beq_iff_eq, az, ← wk] at h ⊢
    exact ⟨⟨fe, ft, rfl, h.1.1.2, h.1.2, h.2⟩, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩

private lemma fB {n a b c : ℕ} {l : List ℕ} (h : (match bK n l [] [] [] 0 with
    | (x, y, z, _) => Nat.beq x.length a && Nat.beq y.length b && Nat.beq z.length c) = true) :
    (l.filter (q2 n · == 1)).length = a ∧ (l.filter (q2 n · == 2)).length = b ∧
    (l.filter (q2 n · == 3)).length = c := by
  rw [bKL] at h
  simp only [List.reverse_nil, List.nil_append, Bool.and_eq_true, nQ, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Exact `f`-vectors `f(parentBall16) = (16, 77, 110, 48)` and `f(∂parentBall16) = (16, 42, 28)`.
-/
theorem parentBall16_fVector :
    (parentBall16.faces.filter fun s => s.card = 1).card = 16 ∧
    (parentBall16.faces.filter fun s => s.card = 2).card = 77 ∧
    (parentBall16.faces.filter fun s => s.card = 3).card = 110 ∧
    (parentBall16.faces.filter fun s => s.card = 4).card = 48 ∧
    ((boundary 3 parentBall16).filter fun s => s.card = 1).card = 16 ∧
    ((boundary 3 parentBall16).filter fun s => s.card = 2).card = 42 ∧
    ((boundary 3 parentBall16).filter fun s => s.card = 3).card = 28 := by
  have f1 := z16.2.1; have f2 := fB (n := 16) (a := 16) (b := 42) (c := 28) (l := v9 16 au) rfl
  have hK := xx; have b16 := xj parentBall16 au wj
  generalize parentBall16 = K at hK b16 ⊢; simp only [wk] at f2; rw [hK, b16]
  exact ⟨(fq y9 jj.2.1 1).trans f1.1, (fq y9 jj.2.1 2).trans f1.2.1,
    (fq y9 jj.2.1 3).trans f1.2.2.1, (fq y9 jj.2.1 4).trans f1.2.2.2,
    (fq au yy.2.1 1).trans f2.1, (fq au yy.2.1 2).trans f2.2.1, (fq au yy.2.1 3).trans f2.2.2⟩

/-- Exact `f`-vectors `f(counterexampleBall15) = (15, 75, 109, 48)` and
`f(∂counterexampleBall15) = (15, 39, 26)`. -/
theorem counterexampleBall15_fVector :
    (counterexampleBall15.faces.filter fun s => s.card = 1).card = 15 ∧
    (counterexampleBall15.faces.filter fun s => s.card = 2).card = 75 ∧
    (counterexampleBall15.faces.filter fun s => s.card = 3).card = 109 ∧
    (counterexampleBall15.faces.filter fun s => s.card = 4).card = 48 ∧
    ((boundary 3 counterexampleBall15).filter fun s => s.card = 1).card = 15 ∧
    ((boundary 3 counterexampleBall15).filter fun s => s.card = 2).card = 39 ∧
    ((boundary 3 counterexampleBall15).filter fun s => s.card = 3).card = 26 := by
  have f1 := z15.2.1; have f2 := (ki z15.2.2.2).2; have hK := j3
  have b15 := xj counterexampleBall15 ak o2
  generalize counterexampleBall15 = K at hK b15 ⊢; rw [hK, b15]
  exact ⟨(fq ah x7.2.1 1).trans f1.1, (fq ah x7.2.1 2).trans f1.2.1,
    (fq ah x7.2.1 3).trans f1.2.2.1, (fq ah x7.2.1 4).trans f1.2.2.2,
    (fq ak g4.2.1 1).trans f2.1, (fq ak g4.2.1 2).trans f2.2.1, (fq ak g4.2.1 3).trans f2.2.2⟩

/-- `parentBall16` has no interior vertices (all `16` vertices lie in `∂parentBall16`). -/
theorem parentBall16_hasNoInteriorVertices : HasNoInteriorVertices 3 parentBall16 :=
  gb parentBall16 au yy.2.1 wj rfl

/-- `counterexampleBall15` has no interior vertices (all `15` vertices lie in its boundary). -/
theorem counterexampleBall15_hasNoInteriorVertices :
    HasNoInteriorVertices 3 counterexampleBall15 :=
  gb counterexampleBall15 ak g4.2.1 o2 rfl

/-- `parentBall16` is shellable. -/
theorem parentBall16_shellable : IsShellable 3 parentBall16 := px.1

/-- `parentBall16` is constructible. -/
theorem parentBall16_constructible : IsConstructible 3 parentBall16 := px.2.1

/-- `parentBall16` is Hochster-constructible. -/
theorem parentBall16_hochsterConstructible : IsHochsterConstructible 3 parentBall16 :=
  parentBall16_constructible.toHochster

/-- `parentBall16` is a topological simplicial `3`-ball (`|B'_{16,48}| ≃ₜ D³`). -/
theorem parentBall16_isSimplicialBall : IsSimplicialBall 3 parentBall16 :=
  ⟨fu parentBall16 y9 (by decide) jj xx,
   let ⟨_, _, φ, _⟩ := px.2.2
   ⟨(Homeomorph.setCongr (sz parentBall16)).trans φ⟩⟩
private lemma gm (r : ℕ) (ts : List ℕ) :
    v4 r ts none = match ts.filter (q5 r ·) with | [t] => some t | _ => none := by
  have h1 : ∀ l x, v4 r l (some x) = if (l.filter (q5 r ·)).isEmpty then some x else none := by
    intro l; induction l with
    | nil => simp [v4]
    | cons t ts ih => intro x; cases h : q5 r t <;> simp [v4, h, ih]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : q5 r t <;>
      simp only [v4, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, ih, h1]
    cases ts.filter (q5 r ·) <;> rfl
private lemma d3L {n fm t r x : ℕ} (ht : t < 2 ^ n) (ht4 : q2 n t = 4)
    (hx : x ∈ d3 fm t r n) : x < 2 ^ n ∧ q2 n x = 3 ∧ q5 fm x = true := by
  have go : ∀ k ≤ n, x ∈ d3 fm t r k → x < 2 ^ n ∧ q2 n x = 3 ∧ q5 fm x = true := by
    intro k; induction k with
    | zero => simp [d3]
    | succ k ih =>
      intro hkn h; simp only [d3] at h; split_ifs at h with htk
      · rw [a9] at h; split_ifs at h with hok
        · rcases List.mem_cons.mp h with rfl | hs
          · have ex : Nat.xor t (Nat.shiftLeft 1 k) = t ^^^ 2 ^ k := by
              change t ^^^ (1 <<< k) = _; rw [k4]
            have xl : Nat.xor t (Nat.shiftLeft 1 k) < 2 ^ n :=
              ex ▸ Nat.xor_lt_two_pow ht (Nat.pow_lt_pow_right (by omega) hkn)
            have he : q8 n (Nat.xor t (Nat.shiftLeft 1 k)) = (q8 n t).erase ⟨k, hkn⟩ := by
              ext i; simp only [k5, mem_erase, ne_eq, Fin.ext_iff, ex, Nat.testBit_xor,
                Nat.testBit_two_pow]
              by_cases e : k = i.1
              · simp [← e, htk]
              · simp [e, Ne.symm e]
            exact ⟨xl, by rw [← x5, he, card_erase_of_mem (k5.mpr htk), x5, ht4], (bQ hok).2⟩
          · exact ih (by omega) hs
        · exact ih (by omega) h
      · exact ih (by omega) h
  exact go n le_rfl hx
private lemma gO {n r t : ℕ} {l : List ℕ} {γ : Finset (Finset (Fin n))} (hr : r < 2 ^ n)
    (hγ : γ ⊆ q1 n l) (hfl : l.filter (q5 r ·) = [t]) (htγ : q8 n t ∈ γ) :
    Odd (γ.filter (q8 n r ⊆ ·)).card := by
  rw [show γ.filter (q8 n r ⊆ ·) = {q8 n t} from sQ (fun s hs => by
      obtain ⟨y, hy, rfl⟩ := z4.mp (hγ (fQ hs).1)
      have : y ∈ l.filter (q5 r ·) := List.mem_filter.mpr ⟨hy, (u5 hr).mpr (fQ hs).2⟩
      rw [hfl, List.mem_singleton] at this; simp [this])
    (singleton_subset_iff.mpr (gQ ⟨htγ, (u5 hr).mp
      (List.mem_filter.mp (hfl ▸ List.mem_singleton_self t)).2⟩)), card_singleton]
  exact odd_one
private lemma gF {n fm : ℕ} : ∀ (k : ℕ) (ts q : List ℕ),
    (∀ t ∈ ts, t < 2 ^ n ∧ q2 n t = 4) →
    (∀ r ∈ q, r < 2 ^ n ∧ q2 n r = 3 ∧ q5 fm r = true) →
    uF n fm k ts q = true → ∀ γ ⊆ q1 n ts, γ.Nonempty →
      ∃ r, r < 2 ^ n ∧ q2 n r = 3 ∧ q5 fm r = true ∧ Odd (γ.filter (q8 n r ⊆ ·)).card := by
  intro k; induction k with
  | zero =>
    intro ts _ _ _ h γ hγ ⟨x, hx⟩; cases ts with
    | nil => exact (notMem_empty x (by simpa [q1] using hγ hx)).elim
    | cons _ _ => cases h
  | succ k ih =>
    intro ts q hts hq h γ hγ ⟨x, hx⟩; cases ts with
    | nil => exact (notMem_empty x (by simpa [q1] using hγ hx)).elim
    | cons a tl => cases q with
      | nil => cases h
      | cons r q =>
        simp only [uF, gm] at h
        have hq' (e) (he : e ∈ q) := hq e (List.mem_cons_of_mem r he)
        rcases hfl : (a :: tl).filter (q5 r ·) with _ | ⟨t, _ | _⟩ <;> rw [hfl] at h
        · exact ih _ q hts hq' h γ hγ ⟨x, hx⟩
        · have hr0 := hq r List.mem_cons_self
          have ht0 := hts t (mQ (hfl ▸ List.mem_singleton_self t))
          by_cases htγ : q8 n t ∈ γ
          · exact ⟨r, hr0.1, hr0.2.1, hr0.2.2, gO hr0.1 hγ hfl htγ⟩
          · have h' : uF n fm k ((a :: tl).erase t) (d3 fm t r n ++ q) = true := by
              dsimp only at h; split_ifs at h
              · rwa [a0] at h
              · exact h
            exact ih _ _ (fun y hy => hts y (eQ hy))
              (fun e he => (List.mem_append.mp he).elim (d3L ht0.1 ht0.2) (hq' e)) h' γ
              (fun s hs => let ⟨y, hy, p⟩ := z4.mp (hγ hs)
                z4.mpr ⟨y, (List.mem_erase_of_ne fun z => htγ (by rwa [← z, p])).mpr hy, p⟩) ⟨x, hx⟩
        · exact ih _ q hts hq' h γ hγ ⟨x, hx⟩
private lemma gA {n : ℕ} : ∀ (rs ts : List ℕ), (∀ r ∈ rs, r < 2 ^ n) → uA ts rs = true →
    ∀ γ ⊆ q1 n ts, γ.Nonempty → ∃ r ∈ rs, Odd (γ.filter (q8 n r ⊆ ·)).card := by
  intro rs; induction rs with
  | nil =>
    intro ts _ h γ hγ ⟨x, hx⟩; cases ts with
    | nil => exact (notMem_empty x (by simpa [q1] using hγ hx)).elim
    | cons _ _ => cases h
  | cons r rs ih =>
    intro ts hr h γ hγ ⟨x, hx⟩; cases ts with
    | nil => exact (notMem_empty x (by simpa [q1] using hγ hx)).elim
    | cons a tl =>
      simp only [uA, gm] at h
      rcases hfl : (a :: tl).filter (q5 r ·) with _ | ⟨t, _ | _⟩ <;> rw [hfl] at h
      · cases h
      · by_cases htγ : q8 n t ∈ γ
        · exact ⟨r, List.mem_cons_self, gO (hr r List.mem_cons_self) hγ hfl htγ⟩
        · have h' : uA ((a :: tl).erase t) rs = true := by
            dsimp only at h; split_ifs at h
            · rwa [a0] at h
            · exact h
          obtain ⟨e, he, ho⟩ := ih _ (fun e he => hr e (List.mem_cons_of_mem r he)) h' γ
            (fun s hs => let ⟨y, hy, p⟩ := z4.mp (hγ hs)
              z4.mpr ⟨y, (List.mem_erase_of_ne fun z => htγ (by rwa [← z, p])).mpr hy, p⟩) ⟨x, hx⟩
          exact ⟨e, List.mem_cons_of_mem r he, ho⟩
      · cases h
private lemma gr {n : ℕ} (K : FinSimplicialComplex (Fin n)) (ts : List ℕ)
    (hp : IsPure 3 K) (hok : ts.Nodup ∧ (∀ t ∈ ts, t < 2 ^ n) ∧ ∀ t ∈ ts, q2 n t = 4)
    (hK : K.faces = q9 (q1 n ts)) (hv : gp n ts = true) :
    IsCombinatorialThreeBall K := by
  simp only [gp, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  have hrl : ∀ r ∈ qx n ts (q2 n · == 3), r < 2 ^ n ∧ q2 n r = 3 := fun r hr =>
    have hm := (wk _ _ _).symm ▸ hr
    ⟨k9 hok.2.1 r (mQ hm), beq_iff_eq.mp (List.mem_filter.mp hm).2⟩
  have hts4 (t) (ht : t ∈ ts) : t < 2 ^ n ∧ q2 n t = 4 := ⟨hok.2.1 t ht, hok.2.2 t ht⟩
  have hdeg : ∀ s ∈ K.faces, s.card = 3 → (K.faces.filter fun t => t.card = 4 ∧ s ⊆ t).card ≤ 2 :=
    fun s hs h3 => by
      rw [ch K.faces ts hok hK]
      have h0 : j5 3 (o1 s) ts ≤ 2 := hv.1.1 _ (by
        rw [← wk, List.mem_filter, f8 hok.2.1, beq_iff_eq]
        rw [hK] at hs; obtain ⟨_, ht, hp'⟩ := mem_biUnion.mp hs
        obtain ⟨t, htm, rfl⟩ := z4.mp ht
        exact ⟨⟨fg (card_pos.mp (by omega)), t, htm, (u5 (qw s)).mpr
          ((g9 s).symm ▸ mem_powerset.mp (mem_erase.mp hp').2)⟩,
          (x5 n _).symm.trans ((g9 s).symm ▸ h3)⟩)
      rw [fl] at h0; omega
  have htop : ∀ {s}, s ∈ K.faces → s.card = 4 → s ∈ q1 n ts := fun hs h4 => by
    rw [hK] at hs; obtain ⟨_, ht, hp'⟩ := mem_biUnion.mp hs
    obtain ⟨t, htm, rfl⟩ := z4.mp ht
    rwa [eq_of_subset_of_card_le (mem_powerset.mp (mem_erase.mp hp').2)
      (by rw [x5, hok.2.2 t htm, h4])]
  refine ⟨hp, hdeg, fun γ hγ hn => ?_, fun v _ =>
    ⟨fun e _ hve he2 hi => hdeg _ hi (by rw [card_insert_of_notMem hve, he2]), fun δ hδ hn => ?_⟩⟩
  · have q0r (r : ℕ) : q5 0 r = true := q5e.mpr (Nat.zero_and r)
    obtain ⟨r, _, h3, _, ho⟩ := gF _ _ _ hts4
      (fun r hr => let g := hrl r (mQ hr); ⟨g.1, g.2, q0r r⟩) hv.1.2 γ
      (fun _ hs => let ⟨a, b⟩ := fQ (hγ hs); htop a b) hn
    exact ⟨q8 n r, (x5 n r).trans h3, ho⟩
  · obtain ⟨r, _, h3, hfm, ho⟩ := gF _ _ _ (fun t ht => hts4 t (mQ ht))
      (fun r hr => let g := hrl r (mQ (mQ hr)); ⟨g.1, g.2, (u5 (u9 v.2)).mpr
        (by rw [r8, singleton_subset_iff, k5]; exact (List.mem_filter.mp hr).2)⟩)
      (hv.2 v.1 (List.mem_range.mpr v.2)) δ
      (fun s hs => by
        have ⟨h1, h4, hvs⟩ := fQ (hδ hs); obtain ⟨t, ht, he⟩ := z4.mp (htop h1 h4)
        exact z4.mpr ⟨t, List.mem_filter.mpr ⟨ht, k5.mp (he.symm ▸ hvs)⟩, he⟩) hn
    have hvr : v ∈ q8 n r := (u5 (u9 v.2)).mp hfm (by rw [r8]; exact mem_singleton_self v)
    exact ⟨(q8 n r).erase v, notMem_erase v _, by rw [card_erase_of_mem hvr, x5, h3],
      by rwa [insert_erase hvr]⟩

/-- `parentBall16` is a combinatorial `3`-ball. -/
theorem parentBall16_isCombinatorialThreeBall : IsCombinatorialThreeBall parentBall16 :=
  gr parentBall16 y9 parentBall16_isSimplicialBall.1 jj xx z16.2.2

/-- `counterexampleBall15` is a combinatorial `3`-ball. -/
theorem counterexampleBall15_isCombinatorialThreeBall :
    IsCombinatorialThreeBall counterexampleBall15 :=
  gr counterexampleBall15 ah counterexampleBall15_isSimplicialBall.1 x7 j3 z15.2.2.1
private lemma cn {a b : List ℕ} (h : c9 a b = true) : q1 15 a = q1 15 b := by
  rcases (Bool.or_eq_true _ _).mp h with e | h
  · rw [beq_iff_eq.mp e]
  · obtain ⟨h1, h2⟩ := bQ h; ext s; simp only [z4]
    exact ⟨fun ⟨m, hm, e⟩ => ⟨m, List.mem_of_elem_eq_true (aQ h1 m hm), e⟩,
      fun ⟨m, hm, e⟩ => ⟨m, List.mem_of_elem_eq_true (aQ h2 m hm), e⟩⟩
private lemma gu {B R U : Finset (Finset (Fin 15))} {r t : Finset (Fin 15)} (rR : r ∈ R)
    (tU : t ∈ U) (rt : r ⊆ t) (r3 : r.card = 3) (hB : ∀ x ∈ B, x.card ≤ 3 ∧ x ∉ R)
    (hR : ∀ x ∈ R, x.card = 3) (hU : ∀ x ∈ U, x.card = 4) (hu : ∀ y ∈ U, r ⊆ y → y = t) :
    CollapsesTo (B ∪ R ∪ U) (B ∪ R.erase r ∪ U.erase t) := by
  have t4 := hU t tU
  refine Relation.ReflTransGen.single ⟨r, mem_union_left _ (mem_union_right _ rR), t,
    mem_union_right _ tU,
    Finset.ssubset_iff_subset_ne.mpr ⟨rt, fun e => by rw [e, t4] at r3; omega⟩, by omega,
    fun ρ hρ hσρ => ?_, ?_⟩
  · have hgt : 3 < ρ.card := r3 ▸ card_lt_card hσρ
    rcases mem_union.mp hρ with hBR | hρU
    · rcases mem_union.mp hBR with g | g
      · have := (hB ρ g).1; omega
      · have := hR ρ g; omega
    · exact hu ρ hρU hσρ.1
  · have rB : r ∉ B := fun g => (hB r g).2 rR
    have rU : r ∉ U := fun g => by have := hU r g; omega
    have tB : t ∉ B := fun g => by have := (hB t g).1; omega
    have tR : t ∉ R := fun g => by have := hR t g; omega
    ext z; simp only [mem_union, mem_erase]
    exact ⟨fun g => g.elim (·.elim (fun h => ⟨fun e => rB (e ▸ h), fun e => tB (e ▸ h),
        .inl (.inl h)⟩) fun ⟨zr, h⟩ => ⟨zr, fun e => tR (e ▸ h), .inl (.inr h)⟩)
        fun ⟨zt, h⟩ => ⟨fun e => rU (e ▸ h), zt, .inr h⟩,
      fun ⟨zr, zt, g⟩ => g.elim (·.elim (.inl ∘ .inl) fun h => .inl (.inr ⟨zr, h⟩))
        fun h => .inr ⟨zt, h⟩⟩
private lemma kd {B D T : Finset (Finset (Fin 15))} {σ : Finset (Fin 15)}
    (hB : ∀ x ∈ B, x.card ≤ 3 ∧ x ∉ insert σ D) (hD : ∀ r ∈ D, r.card = 3)
    (hT : ∀ t ∈ T, t.card = 4) (σ3 : σ.card = 3) (σD : σ ∉ D) (cDT : D.card + 1 = T.card)
    (σ1 : (T.filter (σ ⊆ ·)).card = 1)
    (hcut : ∀ U ⊂ T, U.Nonempty → ∃ r ∈ D, (U.filter (r ⊆ ·)).card = 1) :
    CollapsesTo (B ∪ insert σ D ∪ T) B := by
  let act (U : Finset (Finset (Fin 15))) := D.filter fun r => (U.filter (r ⊆ ·)).Nonempty
  have hst {U : Finset (Finset (Fin 15))} (UT : U ⊂ T) (hn : U.Nonempty) :
      ∃ r ∈ act U, ∃ t ∈ U, r ⊆ t ∧ (∀ y ∈ U, r ⊆ y → y = t) ∧
        act (U.erase t) ⊆ (act U).erase r := by
    obtain ⟨r, rD, h1⟩ := hcut U UT hn; obtain ⟨t, ht⟩ := card_eq_one.mp h1
    have ⟨tU, rt⟩ := fQ (ht ▸ mem_singleton_self t)
    have hu : ∀ y ∈ U, r ⊆ y → y = t := fun y yU ry =>
      mem_singleton.mp (ht ▸ gQ ⟨yU, ry⟩)
    refine ⟨r, gQ ⟨rD, t, gQ ⟨tU, rt⟩⟩, t, tU, rt, hu, fun q hq => ?_⟩
    obtain ⟨qD, y, hy⟩ := fQ hq; obtain ⟨yt, qy⟩ := fQ hy
    exact mem_erase.mpr ⟨fun e => (mem_erase.mp yt).1 (hu y (mem_of_mem_erase yt) (e ▸ qy)),
      gQ ⟨qD, y, gQ ⟨mem_of_mem_erase yt, qy⟩⟩⟩
  have hle : ∀ k (U : Finset (Finset (Fin 15))), U ⊂ T → U.card = k → k ≤ (act U).card := by
    intro k; induction k with
    | zero => intros; omega
    | succ k ih =>
      intro U UT hk; obtain ⟨r, rA, t, tU, _, _, hs⟩ := hst UT (card_pos.mp (by omega))
      have h1 := ih (U.erase t) (Finset.ssubset_of_subset_of_ssubset (erase_subset t U) UT)
        (by rw [card_erase_of_mem tU, hk]; rfl)
      have h2 := card_le_card hs; have := card_pos.mpr ⟨r, rA⟩
      rw [card_erase_of_mem rA] at h2; omega
  have hgo : ∀ k (U : Finset (Finset (Fin 15))), U ⊂ T → U.card = k → (act U).card = k →
      CollapsesTo (B ∪ act U ∪ U) B := by
    intro k; induction k with
    | zero =>
      intro U _ hU hA; obtain rfl := card_eq_zero.mp hU
      rw [card_eq_zero.mp hA, union_empty, union_empty]; exact .refl
    | succ k ih =>
      intro U UT hU hA; obtain ⟨r, rA, t, tU, rt, hu, hs⟩ := hst UT (card_pos.mp (by omega))
      have sU : U.erase t ⊂ T := Finset.ssubset_of_subset_of_ssubset (erase_subset t U) UT
      have cU : (U.erase t).card = k := by rw [card_erase_of_mem tU, hU]; rfl
      have cR : ((act U).erase r).card = k := by rw [card_erase_of_mem rA, hA]; rfl
      have eq : act (U.erase t) = (act U).erase r := eq_of_subset_of_card_le hs (cR ▸ hle k _ sU cU)
      exact (gu rA tU rt (hD r (fQ rA).1)
        (fun x hx => ⟨(hB x hx).1, fun m => (hB x hx).2 (mem_insert_of_mem (fQ m).1)⟩)
        (fun x hx => hD x (fQ hx).1) (fun x hx => hT x (UT.1 hx)) hu).trans
        (eq ▸ ih (U.erase t) sU cU (eq.symm ▸ cR))
  obtain ⟨t₀, ht₀⟩ := card_eq_one.mp σ1
  have ⟨t₀T, σt₀⟩ := fQ (ht₀ ▸ mem_singleton_self t₀)
  have sU : T.erase t₀ ⊂ T := erase_ssubset t₀T
  have cU : (T.erase t₀).card = D.card := by rw [card_erase_of_mem t₀T]; omega
  have eq : act (T.erase t₀) = D := eq_of_subset_of_card_le (filter_subset _ D) (hle _ _ sU cU)
  exact (gu (mem_insert_self σ D) t₀T σt₀ σ3 hB
    (fun x hx => (mem_insert.mp hx).elim (· ▸ σ3) (hD x)) hT
    (fun y yT σy => mem_singleton.mp (ht₀ ▸ gQ ⟨yT, σy⟩))).trans
    ((erase_insert σD).symm ▸ eq ▸ hgo D.card (T.erase t₀) sU cU (eq.symm ▸ rfl))
private lemma kf (vs : List ℕ) (hv : ∀ v ∈ vs, q2 15 v = 1) (bt : ℕ)
    (hbt : bt < 2 ^ 15) (hb3 : q2 15 bt = 3) :
    ∀ (ops : List (ℕ × ℕ)) (es ts fe ft : List ℕ), es.Nodup →
      (∀ x ∈ es, x < 2 ^ 15 ∧ q2 15 x = 2) → ts.Nodup →
      (∀ x ∈ ts, x < 2 ^ 15 ∧ q2 15 x = 3) → (∀ p ∈ ops, p.2 ≠ bt) → qj es ts ops = some (fe, ft) →
      CollapsesTo ((q1 15 vs ∪ q1 15 es ∪ q1 15 ts).erase (q8 15 bt))
        ((q1 15 vs ∪ q1 15 fe ∪ q1 15 ft).erase (q8 15 bt)) := by
  have nk {l : List ℕ} {k y : ℕ} (hl : ∀ x ∈ l, q2 15 x = k) (hy : (q8 15 y).card ≠ k) :
      q8 15 y ∉ q1 15 l := fun g =>
    let ⟨x, hx, q⟩ := z4.mp g; hy (q ▸ (x5 15 x).trans (hl x hx))
  intro ops; induction ops with
  | nil => intro _ _ _ _ _ _ _ _ _ h; cases h; exact .refl
  | cons p ops ih =>
    obtain ⟨e, t⟩ := p; intro es ts fe ft nde hes ndt hts hne h; simp only [qj] at h
    have ⟨hok, h⟩ : (q5 e t && es.contains e &&
        (match v4 e ts none with | some x => Nat.beq x t | none => false)) = true ∧
        qj (es.erase e) (ts.erase t) ops = some (fe, ft) := by
      by_cases g : (q5 e t && es.contains e &&
          match v4 e ts none with | some x => Nat.beq x t | none => false) = true
      · rw [if_pos g] at h; refine ⟨g, ?_⟩; split_ifs at h
        · rwa [a0, a0] at h
        · exact h
      · rw [if_neg g] at h; cases h
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨et, ec⟩, hu0⟩
    have hu : ts.filter (q5 e ·) = [t] := by
      rw [gm] at hu0
      rcases hf : ts.filter (q5 e ·) with _ | ⟨x, _ | _⟩ <;> rw [hf] at hu0
      · cases hu0
      · exact congrArg (· :: []) (Nat.eq_of_beq_eq_true hu0)
      · cases hu0
    have tc : t ∈ ts := (List.mem_filter.mp (hu ▸ List.mem_singleton_self t)).1
    have ⟨el, ep⟩ := hes e ec; have ⟨tl, tp⟩ := hts t tc
    have ce := (x5 15 e).trans ep; have ct := (x5 15 t).trans tp
    have eb : q8 15 e ≠ q8 15 bt := fun q => by
      have := q ▸ ce; rw [x5, hb3] at this; omega
    have tb : q8 15 t ≠ q8 15 bt := fun q => hne _ List.mem_cons_self (k6 tl hbt q)
    refine .head ⟨q8 15 e, mem_erase.mpr ⟨eb, mem_union_left _ (mem_union_right _
        (z4.mpr ⟨e, ec, rfl⟩))⟩, q8 15 t,
      mem_erase.mpr ⟨tb, mem_union_right _ (z4.mpr ⟨t, tc, rfl⟩)⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨(u5 el).mp et, fun q => by rw [q, ct] at ce; omega⟩,
      by omega, fun ρ hρ hσρ => ?_, ?_⟩ (ih _ _ fe ft (nde.erase e)
        (fun x hx => hes x (eQ hx)) (ndt.erase t)
        (fun x hx => hts x (eQ hx))
        (fun q g => hne q (List.mem_cons_of_mem _ g)) h)
    · have c3 : 2 < ρ.card := ce ▸ card_lt_card hσρ
      rcases by simpa only [mem_union, z4] using mem_of_mem_erase hρ with
        (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · rw [x5, hv x hx] at c3; omega
      · rw [x5, (hes x hx).2] at c3; omega
      · exact List.mem_singleton.mp (hu ▸ List.mem_filter.mpr ⟨hx, (u5 el).mpr hσρ.1⟩) ▸ rfl
    · rw [← n4 es e nde (fun x hx => (hes x hx).1) el, ← n4 ts t ndt (fun x hx => (hts x hx).1) tl]
      have ev := nk hv (y := e) (by omega); have et' := nk (fun x hx => (hts x hx).2) (y := e)
        (by omega)
      have tv := nk hv (y := t) (by omega); have te := nk (fun x hx => (hes x hx).2) (y := t)
        (by omega)
      ext z; simp only [mem_erase, mem_union]; refine ⟨?_, fun ⟨ze, zt, zb, g⟩ =>
        ⟨zb, g.elim (·.elim (.inl ∘ .inl) fun m => .inl (.inr ⟨ze, m⟩)) fun m => .inr ⟨zt, m⟩⟩⟩
      rintro ⟨zb, (g | ⟨ze, g⟩) | ⟨zt, g⟩⟩
      · exact ⟨fun q => ev (q ▸ g), fun q => tv (q ▸ g), zb, .inl (.inl g)⟩
      · exact ⟨ze, fun q => te (q ▸ g), zb, .inl (.inr g)⟩
      · exact ⟨fun q => et' (q ▸ g), zt, zb, .inr g⟩
/-- `counterexampleBall15` collapses to `(boundary 3 counterexampleBall15).erase σ` for all `26`
boundary facets `σ`. -/
theorem counterexampleBall15_collapses_all_boundaryFacets :
    ∀ σ ∈ boundaryFacets 3 counterexampleBall15,
      CollapsesTo counterexampleBall15.faces ((boundary 3 counterexampleBall15).erase σ) ∧
      ∀ τ ⊂ σ, τ.Nonempty → τ ∈ (boundary 3 counterexampleBall15).erase σ := by
  have hK := j3; have hB := o2; generalize counterexampleBall15 = K at hK hB ⊢
  have hdt0 := v0 (n := 15) (k := 3) (l := aj) rfl
  have hd2 (r) (hr : r ∈ aj) : (ah.filter (q5 r ·)).length = 2 := beq_iff_eq.mp
    ((List.all_eq_true (l := aj) (p := fun r => (ah.filter (q5 r ·)).length == 2)).mp rfl r hr)
  have hdtS (r) (hr : r ∈ aj) : 0 < r ∧ ∃ t ∈ ah, q5 r t = true := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] using
      (List.all_eq_true (l := aj) (p := fun r => decide (0 < r) && ah.any (q5 r ·))).mp rfl r hr
  have hdtB (b) (hb : b ∈ ak) : b ∉ aj := by
    simpa only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] using
      (List.all_eq_true (l := ak) (p := (!aj.contains ·))).mp rfl b hb
  have hne : f0.all (!ak.contains ·.2) = true := rfl
  have hfeq (s : Finset (Fin 15)) : (q1 15 ah).filter (s ⊆ ·) =
      K.faces.filter (fun t => t.card = 4 ∧ s ⊆ t) := by
    ext z; simp only [mem_filter, ← and_assoc]; refine and_congr_left fun _ => ⟨fun hz => ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := z4.mp hz
      have c4 := (x5 15 t).trans (x7.2.2 t ht)
      exact ⟨hK ▸ mem_biUnion.mpr ⟨_, hz, mem_erase.mpr
        ⟨(card_pos.mp (by omega)).ne_empty, mem_powerset.mpr Subset.rfl⟩⟩, c4⟩
    · rintro ⟨hz, c4⟩; obtain ⟨_, ht, hp⟩ := mem_biUnion.mp (hK ▸ hz)
      obtain ⟨t, htm, rfl⟩ := z4.mp ht
      rwa [eq_of_subset_of_card_le (mem_powerset.mp (mem_erase.mp hp).2)
        (by rw [x5, x7.2.2 t htm, c4])]
  have hcut : ∀ U ⊂ q1 15 ah, U.Nonempty →
      ∃ r ∈ q1 15 aj, (U.filter (r ⊆ ·)).card = 1 := fun U hUT hn => by
    have htl {W} (hW : W ⊆ q1 15 ah) (h0 : q8 15 1049 ∉ W) (wn : W.Nonempty) :
        ∃ r ∈ aj, Odd (W.filter (q8 15 r ⊆ ·)).card :=
      gA aj ah.tail hdt0.2.1 rfl W (fun s hs =>
        let ⟨t, ht, e⟩ := z4.mp (hW hs)
        z4.mpr ⟨t, (List.mem_cons.mp ht).resolve_left fun q => h0 (by rwa [← q, e]), e⟩) wn
    have h2 (r) (hr : r ∈ aj) : ((q1 15 ah).filter (q8 15 r ⊆ ·)).card = 2 := by
      rw [hfeq, ch _ ah x7 hK, k6 (qw _) (hdt0.2.1 r hr) (g9 _), hd2 r hr]
    obtain ⟨r, hr, ho⟩ : ∃ r ∈ aj, Odd (U.filter (q8 15 r ⊆ ·)).card := by
      by_cases h0 : q8 15 1049 ∈ U
      · obtain ⟨r, hr, ⟨k, hk⟩⟩ := htl sdiff_subset (fun g => (mem_sdiff.mp g).2 h0)
          (sdiff_nonempty.mpr hUT.not_subset)
        have hs : (U.filter (q8 15 r ⊆ ·)).card +
            ((q1 15 ah \ U).filter (q8 15 r ⊆ ·)).card = 2 := by
          rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_right),
            ← filter_union, union_sdiff_of_subset hUT.1, h2 r hr]
        exact ⟨r, hr, by rw [Nat.odd_iff]; omega⟩
      · exact htl hUT.1 h0 hn
    have hle := h2 r hr ▸ card_le_card (filter_subset_filter _ hUT.1)
    obtain ⟨k, hk⟩ := ho; exact ⟨q8 15 r, z4.mpr ⟨r, hr, rfl⟩, by omega⟩
  have hmc {l : List ℕ} (nd : l.Nodup) (lt : ∀ x ∈ l, x < 2 ^ 15) : (q1 15 l).card = l.length :=
    (List.toFinset_card_of_nodup (nd.map_on fun a ha b hb => k6 (lt a ha) (lt b hb))).trans
      (List.length_map _)
  obtain ⟨fe, ft, hr, e1, e2, e3⟩ := (ki z15.2.2.2).1
  simp only [← wk, List.filter_filter] at hr e1
  have fl : (fun m => !aj.contains m && (q2 15 m == 3)) =
      fun m => (q2 15 m == 3) && !aj.contains m := funext fun _ => Bool.and_comm _ _
  rw [fl] at hr
  intro σ hσ; refine ⟨?_, fun τ hτσ hτn => mem_erase.mpr ⟨hτσ.ne, mem_filter.mpr
    ⟨K.down_closed σ (fQ hσ).1 τ hτσ.1 hτn, σ, hσ, hτσ.1⟩⟩⟩
  obtain ⟨bt, hbt, rfl⟩ := z4.mp (hB ▸ hσ); have btl := g4.2.1 bt hbt
  let cm := v9 15 ah
  let sk := cm.filter fun m => decide (q2 15 m ≤ 3) && !aj.contains m
  have hsk_lt : ∀ x ∈ sk, x < 2 ^ 15 := fun x hx =>
    k9 x7.2.1 x (mQ hx)
  have hsk_nd : sk.Nodup := (kk 15 ah).filter _
  have hf : K.faces = q1 15 cm := by
    rw [hK, zk _ x7.2.1]
  have hpart : K.faces = q1 15 (sk.erase bt) ∪ insert (q8 15 bt) (q1 15 aj) ∪ q1 15 ah := by
    obtain ⟨x, hx, he⟩ := z4.mp (hf ▸ (fQ hσ).1)
    have hbtc : bt ∈ cm := k6 (k9 x7.2.1 x hx) btl he ▸ hx
    rw [hf]; ext s; simp only [z4, mem_union, mem_insert]; constructor
    · rintro ⟨m, hm, rfl⟩; by_cases h3 : q2 15 m ≤ 3
      · by_cases hd : m ∈ aj
        · exact .inl (.inr (.inr ⟨m, hd, rfl⟩))
        · by_cases hb : m = bt
          · exact .inl (.inr (.inl (hb ▸ rfl)))
          · exact .inl (.inl ⟨m, (List.mem_erase_of_ne hb).mpr
              (List.mem_filter.mpr ⟨hm, by simp [h3, hd]⟩), rfl⟩)
      · obtain ⟨_, t, ht, hs⟩ := (f8 x7.2.1 m).mp hm
        exact .inr ⟨t, ht, (eq_of_subset_of_card_le ((u5 (k9 x7.2.1 m hm)).mp hs)
          (by rw [x5, x5, x7.2.2 t ht]; omega)).symm⟩
    · rintro ((⟨m, hm, rfl⟩ | (rfl | ⟨m, hm, rfl⟩)) | ⟨t, ht, rfl⟩)
      · exact ⟨m, mQ (eQ hm), rfl⟩
      · exact ⟨bt, hbtc, rfl⟩
      · exact ⟨m, (f8 x7.2.1 m).mpr (hdtS m hm), rfl⟩
      · exact ⟨t, (f8 x7.2.1 t).mpr ⟨Nat.pos_of_ne_zero fun e =>
          absurd (e ▸ x7.2.2 t ht) (by decide), t, ht, q5e.mpr (Nat.and_self t)⟩, rfl⟩
  have h1 := hpart ▸ kd (fun s hs => by
      obtain ⟨x, hx, rfl⟩ := z4.mp hs; have xm := eQ hx
      obtain ⟨p1, p2⟩ := bQ (List.mem_filter.mp xm).2
      refine ⟨(x5 15 x).trans_le (of_decide_eq_true p1), fun g =>
        (mem_insert.mp g).elim (fun e => ?_) fun m => ?_⟩
      · obtain rfl := k6 (hsk_lt x xm) btl e
        have := List.nodup_iff_count_le_one.mp hsk_nd x
        have := List.count_erase_self (a := x) (l := sk)
        have := List.count_pos_iff.mpr hx; omega
      · obtain ⟨y, hy, e⟩ := z4.mp m; obtain rfl := k6 (hsk_lt x xm) (hdt0.2.1 y hy) e.symm
        rw [List.contains_iff_mem.mpr hy] at p2; cases p2)
    (fun _ h => let ⟨r, hr, e⟩ := z4.mp h; e ▸ (x5 15 r).trans (hdt0.2.2 r hr))
    (fun _ h => let ⟨t, ht, e⟩ := z4.mp h; e ▸ (x5 15 t).trans (x7.2.2 t ht))
    ((x5 15 bt).trans (g4.2.2 bt hbt))
    (fun g => let ⟨r, hr, e⟩ := z4.mp g; hdtB bt hbt (k6 (hdt0.2.1 r hr) btl e ▸ hr))
    (by rw [hmc hdt0.1 hdt0.2.1, hmc x7.1 x7.2.1]; decide)
    ((hfeq _).symm ▸ (fQ hσ).2.2) hcut
  rw [← n4 sk bt hsk_nd hsk_lt btl] at h1
  have hsp : q1 15 sk = q1 15 (cm.filter (q2 15 · == 1)) ∪ q1 15 (cm.filter (q2 15 · == 2)) ∪
      q1 15 (cm.filter fun m => (q2 15 m == 3) && !aj.contains m) := by
    ext s; simp only [sk, z4, mem_union, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      beq_iff_eq]
    refine ⟨fun ⟨m, ⟨hm, h3, nd⟩, e⟩ => ?_, fun g => ?_⟩
    · have hp : 0 < q2 15 m := x5 15 m ▸ card_pos.mpr (b9 ((f8 x7.2.1 m).mp hm).1 (k9 x7.2.1 m hm))
      rcases (by omega : q2 15 m = 1 ∨ q2 15 m = 2 ∨ q2 15 m = 3) with c | c | c
      exacts [.inl (.inl ⟨m, ⟨hm, c⟩, e⟩), .inl (.inr ⟨m, ⟨hm, c⟩, e⟩), .inr ⟨m, ⟨hm, c, nd⟩, e⟩]
    · rcases g with (⟨m, ⟨hm, c⟩, e⟩ | ⟨m, ⟨hm, c⟩, e⟩) | ⟨m, ⟨hm, c, nd⟩, e⟩
      · exact ⟨m, ⟨hm, by omega, fun d => by have := hdt0.2.2 m d; omega⟩, e⟩
      · exact ⟨m, ⟨hm, by omega, fun d => by have := hdt0.2.2 m d; omega⟩, e⟩
      · exact ⟨m, ⟨hm, by omega, nd⟩, e⟩
  have hcol := kf (cm.filter (q2 15 · == 1)) (fun _ h => beq_iff_eq.mp (List.mem_filter.mp h).2)
    bt btl (g4.2.2 bt hbt) f0 (cm.filter (q2 15 · == 2))
    (cm.filter fun m => (q2 15 m == 3) && !aj.contains m) fe ft ((kk 15 ah).filter _)
    (fun x h => ⟨k9 x7.2.1 x (mQ h),
      beq_iff_eq.mp (List.mem_filter.mp h).2⟩) ((kk 15 ah).filter _)
    (fun x h => ⟨k9 x7.2.1 x (mQ h),
      beq_iff_eq.mp (bQ (List.mem_filter.mp h).2).1⟩)
    (fun q hq e => by
      have h' := aQ hne q hq
      rw [e, List.contains_iff_mem.mpr hbt] at h'; cases h') hr
  have hfin : q1 15 (cm.filter (q2 15 · == 1)) ∪ q1 15 fe ∪ q1 15 ft = boundary 3 K := by
    rw [cn e1, cn e2, cn e3, xj _ ak hB, ← zk _ g4.2.1]
    ext s; simp only [z4, mem_union, List.mem_filter, beq_iff_eq]
    refine ⟨fun g => ?_, fun ⟨m, hm, e⟩ => ?_⟩
    · rcases g with (⟨m, ⟨hm, _⟩, e⟩ | ⟨m, ⟨hm, _⟩, e⟩) | ⟨m, ⟨hm, _⟩, e⟩ <;> exact ⟨m, hm, e⟩
    · obtain ⟨m0, b, hb, sb⟩ := (f8 g4.2.1 m).mp hm
      have ml := k9 g4.2.1 m hm
      have p0 : 0 < q2 15 m := x5 15 m ▸ card_pos.mpr (b9 m0 ml)
      have p3 : q2 15 m ≤ 3 := by
        have := card_le_card ((u5 ml).mp sb)
        rwa [x5, x5, g4.2.2 b hb] at this
      rcases (by omega : q2 15 m = 1 ∨ q2 15 m = 2 ∨ q2 15 m = 3) with c | c | c
      exacts [.inl (.inl ⟨m, ⟨hm, c⟩, e⟩), .inl (.inr ⟨m, ⟨hm, c⟩, e⟩), .inr ⟨m, ⟨hm, c⟩, e⟩]
  exact (hsp ▸ h1).trans (hfin ▸ hcol)
private def o4 (p q : Equiv.Perm (Fin 3)) : Bool := (p 0 == q 0) && (p 1 == q 1) && (p 2 == q 2)
private lemma h7 {p q : Equiv.Perm (Fin 3)} (h : o4 p q = true) : p = q := by
  simp only [o4, Bool.and_eq_true, beq_iff_eq] at h; ext i
  rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with e | e | e
  exacts [congrArg Fin.val ((Fin.ext e : i = 0) ▸ h.1.1),
    congrArg Fin.val ((Fin.ext e : i = 1) ▸ h.1.2), congrArg Fin.val ((Fin.ext e : i = 2) ▸ h.2)]
private def fC (u v : ℕ) : ℕ :=
  let r (a b : ℕ) : ℕ := if Nat.beq a 9 && Nat.beq b 12 then 4
    else if Nat.beq a 6 && Nat.beq b 12 then 5
    else if (Nat.beq a 7 || Nat.beq a 8) && Nat.beq b 12 then 1
    else if (Nat.beq a 3 && Nat.beq b 4) || (Nat.beq a 4 && (Nat.beq b 10 || Nat.beq b 12)) ||
      (Nat.beq a 5 && Nat.beq b 12) || (Nat.beq a 6 && (Nat.beq b 7 || Nat.beq b 9)) ||
      (Nat.beq a 9 && Nat.beq b 10) then 2
    else if (Nat.beq a 5 && (Nat.beq b 6 || Nat.beq b 8 || Nat.beq b 13)) ||
      (Nat.beq a 6 && Nat.beq b 11) || (Nat.beq a 8 && Nat.beq b 9) ||
      (Nat.beq a 9 && Nat.beq b 13) || (Nat.beq a 10 && (Nat.beq b 11 || Nat.beq b 12)) ||
      (Nat.beq a 11 && Nat.beq b 13) || (Nat.beq a 13 && Nat.beq b 14) then 3 else 0
  if Nat.ble u v then r u v else match r v u with | 4 => 5 | 5 => 4 | c => c
private def fP : ℕ → Equiv.Perm (Fin 3)
  | 1 => Equiv.swap 0 1 | 2 => Equiv.swap 1 2 | 3 => Equiv.swap 0 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2 | 5 => Equiv.swap 1 2 * Equiv.swap 0 1 | _ => 1
private lemma fE (u v : Fin 15) : foxEdgePerm u v = fP (fC u.1 v.1) :=
  have e : (List.finRange 15).all (fun a : Fin 15 => (List.finRange 15).all fun b =>
    o4 (foxEdgePerm a b) (fP (fC a.1 b.1))) = true := rfl
  h7 (aQ (aQ e u (List.mem_finRange u)) v (List.mem_finRange v))
private def fM (a b : ℕ) : ℕ :=
  let g (c x : ℕ) := match c, x with
    | 1, 0 => 1 | 1, 1 => 0 | 2, 1 => 2 | 2, 2 => 1 | 3, 0 => 2 | 3, 2 => 0
    | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0 | 5, 0 => 2 | 5, 1 => 0 | 5, 2 => 1 | _, y => y
  match g a (g b 0), g a (g b 1) with
  | 1, 0 => 1 | 0, 2 => 2 | 2, 1 => 3 | 1, 2 => 4 | 2, 0 => 5 | _, _ => 0
private lemma fK {a b : ℕ} (ha : a < 6) (hb : b < 6) : fP a * fP b = fP (fM a b) :=
  have e : (List.range 6).all (fun x => (List.range 6).all fun y =>
    o4 (fP x * fP y) (fP (fM x y))) = true := rfl
  h7 (aQ (aQ e a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))
private lemma fL {u v : ℕ} (hu : u < 15) (hv : v < 15) : fC u v < 6 :=
  have e : (List.range 15).all (fun a => (List.range 15).all fun b => Nat.ble (fC a b) 5) = true :=
    rfl
  Nat.lt_succ_of_le (Nat.le_of_ble_eq_true
    (aQ (aQ e u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)))
private lemma pw : (∀ u : Fin 15, foxEdgePerm u u = 1) ∧
    (∀ t ∈ ah, ∀ u ∈ x9 15 t, ∀ v ∈ x9 15 t, ∀ w ∈ x9 15 t,
      3 ≤ u.1 → 3 ≤ v.1 → 3 ≤ w.1 → foxEdgePerm u v * foxEdgePerm v w = foxEdgePerm u w) ∧
    (∀ b ∈ ak, ∀ u ∈ x9 15 b, ∀ v ∈ x9 15 b, 3 ≤ u.1 → 3 ≤ v.1 → foxEdgePerm u v = 1) := by
  have h0 (u : Fin 15) : foxEdgePerm u u = 1 :=
    have e : (List.range 15).all (fun x => Nat.beq (fC x x) 0) = true := rfl
    (fE u u).trans (congrArg fP (Nat.eq_of_beq_eq_true (aQ e u.1 (List.mem_range.mpr u.2))))
  have h1 : ah.all (fun t => match (List.range 15).filter fun i => Nat.ble 3 i && Nat.testBit t i
      with | vs => vs.all fun u => vs.all fun v => vs.all fun w =>
        Nat.beq (fM (fC u v) (fC v w)) (fC u w)) = true := rfl
  have h2 : ak.all (fun b => match (List.range 15).filter fun i => Nat.ble 3 i && Nat.testBit b i
      with | vs => vs.all fun u => vs.all fun v => Nat.beq (fC u v) 0) = true := rfl
  have mr {m : ℕ} {u : Fin 15} (hu : u ∈ x9 15 m) (u3 : 3 ≤ u.1) :
      u.1 ∈ (List.range 15).filter fun i => Nat.ble 3 i && Nat.testBit m i :=
    List.mem_filter.mpr ⟨List.mem_range.mpr u.2, Bool.and_eq_true_iff.mpr
      ⟨by simpa [Nat.ble_eq] using u3, (List.mem_filter.mp hu).2⟩⟩
  refine ⟨h0, fun t ht u hu v hv w hw u3 v3 w3 => ?_, fun b hb u hu v hv u3 v3 => ?_⟩
  · rw [fE u v, fE v w, fE u w, fK (fL u.2 v.2) (fL v.2 w.2)]
    exact congrArg fP (Nat.eq_of_beq_eq_true (aQ (aQ (aQ (aQ h1 t ht) _ (mr hu u3)) _ (mr hv v3))
      _ (mr hw w3)))
  · rw [fE u v]
    exact congrArg fP (Nat.eq_of_beq_eq_true (aQ (aQ (aQ h2 b hb) _ (mr hu u3)) _ (mr hv v3)))
private lemma yj {K : FinSimplicialComplex (Fin 15)} (hK : K.faces = q9 (q1 15 ah))
    {σ : Finset (Fin 15)} (hσ : σ ∈ K.faces \ triangleCycleFaces 0 1 2) :
    foxAnchor σ ∈ σ ∧ 3 ≤ (foxAnchor σ).1 := by
  have ⟨hsK, hsKc⟩ := mem_sdiff.mp hσ
  have hne : (σ.filter fun i : Fin 15 => 3 ≤ i.1).Nonempty := by
    by_contra h0
    have ht : ∀ i ∈ σ, i = 0 ∨ i = 1 ∨ i = 2 := fun i hi => by
      have : i.1 < 3 := by by_contra; exact h0 ⟨i, gQ ⟨hi, by omega⟩⟩
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
      exacts [.inl (Fin.ext h), .inr (.inl (Fin.ext h)), .inr (.inr (Fin.ext h))]
    have go {a b : Fin 15} (hs : ∀ x ∈ σ, x = a ∨ x = b)
        (h12 : ({a, b} : Finset (Fin 15)) ∈ triangleCycleFaces 0 1 2)
        (h1 : ({a} : Finset (Fin 15)) ∈ triangleCycleFaces 0 1 2)
        (h2 : ({b} : Finset (Fin 15)) ∈ triangleCycleFaces 0 1 2) : False := hsKc <| by
      by_cases ca : a ∈ σ <;> by_cases cb : b ∈ σ
      · rw [sQ (fun x hx => by rcases hs x hx with rfl | rfl <;> simp)
          (insert_subset_iff.mpr ⟨ca, singleton_subset_iff.mpr cb⟩)]; exact h12
      · rw [sQ (fun x hx => mem_singleton.mpr
          ((hs x hx).resolve_right fun e => cb (e ▸ hx))) (singleton_subset_iff.mpr ca)]; exact h1
      · rw [sQ (fun x hx => mem_singleton.mpr
          ((hs x hx).resolve_left fun e => ca (e ▸ hx))) (singleton_subset_iff.mpr cb)]; exact h2
      · exact (K.nonempty_of_mem σ hsK).elim fun x hx =>
          (hs x hx).elim (fun e => (ca (e ▸ hx)).elim) fun e => (cb (e ▸ hx)).elim
    by_cases c0 : (0 : Fin 15) ∈ σ
    · by_cases c1 : (1 : Fin 15) ∈ σ
      · by_cases c2 : (2 : Fin 15) ∈ σ
        · have heq : σ = {0, 1, 2} := sQ
            (fun x hx => by rcases ht x hx with rfl | rfl | rfl <;> simp)
            (insert_subset_iff.mpr ⟨c0, insert_subset_iff.mpr ⟨c1, singleton_subset_iff.mpr c2⟩⟩)
          rw [heq, ← v8 (0 : Fin 15) 1 2, hK] at hsK
          exact absurd ((cg x7.2.1 (m := m3 0 1 2) (by decide)).mpr hsK) (by decide)
        · exact go (a := 0) (b := 1) (fun x hx => (ht x hx).imp_right fun o =>
            o.resolve_right fun e => c2 (e ▸ hx)) (by simp [triangleCycleFaces])
            (by simp [triangleCycleFaces]) (by simp [triangleCycleFaces])
      · exact go (a := 2) (b := 0) (fun x hx => (ht x hx).elim .inr fun o =>
          .inl (o.resolve_left fun e => c1 (e ▸ hx))) (by simp [triangleCycleFaces])
          (by simp [triangleCycleFaces]) (by simp [triangleCycleFaces])
    · exact go (a := 1) (b := 2) (fun x hx => (ht x hx).resolve_left fun e => c0 (e ▸ hx))
        (by simp [triangleCycleFaces]) (by simp [triangleCycleFaces]) (by simp [triangleCycleFaces])
  obtain ⟨a, ha⟩ := min_of_nonempty hne
  exact (show foxAnchor σ = a by simp [foxAnchor, ha]; rfl) ▸ fQ (mem_of_min ha)

/-- Non-cyclic Fox `S₃`-connection outside `{0, 1, 2}` on `counterexampleBall15`. -/
theorem counterexampleBall15_fox_obstruction :
    ({0, 1} : Finset (Fin 15)) ∈ boundary 3 counterexampleBall15 ∧
    ({0, 2} : Finset (Fin 15)) ∈ counterexampleBall15.faces ∧
    ({0, 2} : Finset (Fin 15)) ∉ boundary 3 counterexampleBall15 ∧
    ({1, 2} : Finset (Fin 15)) ∈ counterexampleBall15.faces ∧
    ({1, 2} : Finset (Fin 15)) ∉ boundary 3 counterexampleBall15 ∧
    ({0, 1, 2} : Finset (Fin 15)) ∉ counterexampleBall15.faces ∧
    IsFlatConnection (counterexampleBall15.faces \ triangleCycleFaces 0 1 2) foxConnection ∧
    IsGaugeTrivial (boundary 3 counterexampleBall15 \ triangleCycleFaces 0 1 2) foxConnection ∧
    ¬ IsGaugeCyclic (counterexampleBall15.faces \ triangleCycleFaces 0 1 2) foxConnection := by
  have hK := j3; have hB := o2; generalize counterexampleBall15 = K at hK hB ⊢
  have bF {m : ℕ} (hm : m < 2 ^ 15) : (decide (0 < m) && ah.any (q5 m ·)) = true ↔
        q8 15 m ∈ K.faces := hK ▸ cg x7.2.1 hm
  have bB {m : ℕ} (hm : m < 2 ^ 15) :
      (decide (0 < m) && ak.any (q5 m ·)) = true ↔ q8 15 m ∈ boundary 3 K :=
    (xj K ak hB).symm ▸ cg g4.2.1 hm
  have htri : ∀ {u v w : Fin 15} {ρ}, 3 ≤ u.1 → 3 ≤ v.1 → 3 ≤ w.1 →
      ρ ∈ K.faces → u ∈ ρ → v ∈ ρ → w ∈ ρ →
      foxEdgePerm u v * foxEdgePerm v w = foxEdgePerm u w := fun {u v w _} u3 v3 w3 hρ hu hv hw =>
    by rw [hK] at hρ; obtain ⟨_, ht, hp⟩ := mem_biUnion.mp hρ
       obtain ⟨m, hm, rfl⟩ := z4.mp ht; have hs := mem_powerset.mp (mem_erase.mp hp).2
       exact pw.2.1 m hm u (u7.mpr (hs hu)) v (u7.mpr (hs hv)) w (u7.mpr (hs hw)) u3 v3 w3
  have nB {m : ℕ} (hm : m < 2 ^ 15) (e : (decide (0 < m) && ak.any (q5 m ·)) = false)
      (h : q8 15 m ∈ boundary 3 K) : False := Bool.false_ne_true (e.symm.trans ((bB hm).mpr h))
  refine ⟨f3 (0 : Fin 15) 1 ▸ (bB (by decide)).mp rfl,
    f3 (0 : Fin 15) 2 ▸ (bF (by decide)).mp rfl,
    fun h => nB (by decide) rfl ((f3 (0 : Fin 15) 2).symm ▸ h),
    f3 (1 : Fin 15) 2 ▸ (bF (by decide)).mp rfl,
    fun h => nB (by decide) rfl ((f3 (1 : Fin 15) 2).symm ▸ h),
    fun h => Bool.false_ne_true (Eq.trans (rfl : false = _)
      ((bF (m := m3 0 1 2) (by decide)).mpr ((v8 (0 : Fin 15) 1 2).symm ▸ h))),
    ⟨fun _ _ => pw.1 _, fun _ hσ _ hτ _ hρ st tr =>
      let ⟨a1, a3⟩ := yj hK hσ; let ⟨b1, b3⟩ := yj hK hτ
      let ⟨c1, c3⟩ := yj hK hρ
      htri a3 b3 c3 (mem_sdiff.mp hρ).1 (tr (st a1)) (tr b1) c1⟩,
    ⟨fun _ => 1, fun _ hσ _ hτ st => ?_⟩, ?_⟩
  · have ⟨τb, τk⟩ := mem_sdiff.mp hτ; have ⟨σb, σk⟩ := mem_sdiff.mp hσ
    have ⟨a1, a3⟩ := yj hK (mem_sdiff.mpr ⟨(fQ σb).1, σk⟩)
    have ⟨b1, b3⟩ := yj hK (mem_sdiff.mpr ⟨(fQ τb).1, τk⟩)
    obtain ⟨t, ht, hτt⟩ := (fQ τb).2; obtain ⟨m, hm, rfl⟩ := z4.mp (hB ▸ ht)
    simpa [foxConnection] using pw.2.2 m hm _ (u7.mpr (hτt (st a1))) _ (u7.mpr (hτt b1)) a3 b3
  · rintro ⟨γ, g, hg⟩; set H := Subgroup.zpowers γ
    have hnK : ∀ {s : Finset (Fin 15)} {x}, x ∈ s → 3 ≤ x.1 → s ∉ triangleCycleFaces 0 1 2 := by
      rintro s x hxs hx3 h; rcases by simpa [triangleCycleFaces] using h with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_insert, mem_singleton, Fin.ext_iff] at hxs; omega)
    have ha1 : ∀ x : Fin 15, 3 ≤ x.1 → foxAnchor {x} = x := fun x hx => by
      rw [foxAnchor, show ({x} : Finset (Fin 15)).filter (3 ≤ ·.1) = {x} by
        ext i; simp only [mem_filter, mem_singleton]; exact ⟨And.left, fun e => ⟨e, e ▸ hx⟩⟩,
        min_singleton]; rfl
    have hedge (u v : Fin 15) (u3 : 3 ≤ u.1) (v3 : 3 ≤ v.1)
        (hm : (decide (0 < m2 u.1 v.1) && ah.any (q5 (m2 u.1 v.1) ·)) = true) :
        (g {u})⁻¹ * foxEdgePerm u v * g {v} ∈ H := by
      have eK : ({u, v} : Finset _) ∈ K.faces :=
        f3 u v ▸ (bF (Nat.or_lt_two_pow (u9 u.2) (u9 v.2))).mp hm
      have eX := mem_sdiff.mpr ⟨eK, hnK (mem_insert_self u _) u3⟩
      have uX := mem_sdiff.mpr ⟨K.down_closed _ eK _ (by simp) (by simp),
        hnK (mem_singleton_self u) u3⟩
      have vX := mem_sdiff.mpr ⟨K.down_closed _ eK _ (by simp) (by simp),
        hnK (mem_singleton_self v) v3⟩
      obtain ⟨am, a3⟩ := yj hK eX
      have hi := mul_eq_one_iff_inv_eq.mp (pw.1 v ▸ htri v3 a3 v3 eK (by simp) am (by simp))
      have hp := H.mul_mem (hg {u} uX {u, v} eX (by simp)) (H.inv_mem (hg {v} vX {u, v} eX
        (by simp)))
      simp only [foxConnection, ha1 u u3, ha1 v v3, mul_inv_rev, inv_inv] at hp
      have eq : (g {u})⁻¹ * foxEdgePerm u v * g {v} =
          (g {u})⁻¹ * foxEdgePerm u (foxAnchor {u, v}) * g {u, v} *
            ((g {u, v})⁻¹ * (foxEdgePerm v (foxAnchor {u, v}))⁻¹ * g {v}) := by
        rw [← htri u3 a3 v3 eK (by simp) am (by simp), ← hi]
        simp only [mul_assoc, mul_inv_cancel_left]
      exact eq ▸ hp
    have hlp (a b c : Fin 15) (ha : 3 ≤ a.1) (hb : 3 ≤ b.1) (hc : 3 ≤ c.1)
        (e1 : (decide (0 < m2 a.1 b.1) && ah.any (q5 (m2 a.1 b.1) ·)) = true)
        (e2 : (decide (0 < m2 b.1 c.1) && ah.any (q5 (m2 b.1 c.1) ·)) = true)
        (e3 : (decide (0 < m2 c.1 a.1) && ah.any (q5 (m2 c.1 a.1) ·)) = true) :
        ∃ k : ℤ, γ ^ k = (g {a})⁻¹ * (foxEdgePerm a b * foxEdgePerm b c * foxEdgePerm c a) *
          g {a} := Subgroup.mem_zpowers_iff.mp
      (by have h := H.mul_mem (H.mul_mem (hedge a b ha hb e1) (hedge b c hb hc e2))
            (hedge c a hc ha e3)
          simpa only [mul_assoc, mul_inv_cancel_left] using h)
    obtain ⟨k₁, hk₁⟩ := hlp 10 12 3 (by decide) (by decide) (by decide) rfl rfl rfl
    obtain ⟨k₂, hk₂⟩ := hlp 10 6 12 (by decide) (by decide) (by decide) rfl rfl rfl
    have hc : γ ^ k₁ * γ ^ k₂ = γ ^ k₂ * γ ^ k₁ := by rw [← zpow_add, ← zpow_add, add_comm]
    rw [hk₁, hk₂] at hc; simp only [mul_assoc, mul_inv_cancel_left] at hc
    have he := mul_right_cancel (b := g {10})
      (by simpa only [← mul_assoc] using mul_left_cancel (a := (g {10})⁻¹) hc)
    rw [fE, fE, fE, fE, fE, fE] at he
    exact absurd (congrArg (· (0 : Fin 3)) he) (by decide)
private lemma kl {n : ℕ} (K : FinSimplicialComplex (Fin n))
    (hc : (K.faces.filter fun s => s.card = 1).card = n) : vertices K = univ :=
  eq_univ_of_card _ (((card_bij (fun v _ => ({v} : Finset (Fin n)))
    (fun v hv => let ⟨s, hs, vs⟩ := mem_biUnion.mp hv
      gQ ⟨K.down_closed s hs _ (singleton_subset_iff.mpr vs) (singleton_nonempty v),
        card_singleton v⟩)
    (fun _ _ _ _ h => singleton_injective h) fun s hs =>
      let ⟨v, hv⟩ := card_eq_one.mp (fQ hs).2
      ⟨v, mem_biUnion.mpr ⟨s, (fQ hs).1, by rw [hv]; exact mem_singleton_self v⟩,
        hv.symm⟩).trans
    hc).trans (Fintype.card_fin n).symm)

end ConcreteCerts

/-- `counterexampleBall15` is not Hochster-constructible. -/
theorem counterexampleBall15_not_hochsterConstructible :
    ¬ IsHochsterConstructible 3 counterexampleBall15 := fun hHC =>
  counterexampleBall15_fox_obstruction.2.2.2.2.2.2.2.2
    (three_edge_cycle_gauge_cyclic_of_hochsterConstructible
      counterexampleBall15_isCombinatorialThreeBall hHC (by decide) (by decide) (by decide)
      counterexampleBall15_fox_obstruction.2.2.2.2.2.2.1
      counterexampleBall15_fox_obstruction.2.2.2.2.2.2.2.1)

/-- `counterexampleBall15` is not constructible. -/
theorem counterexampleBall15_not_constructible : ¬ IsConstructible 3 counterexampleBall15 :=
  fun h => counterexampleBall15_not_hochsterConstructible h.toHochster

/-- `counterexampleBall15` is not shellable. -/
theorem counterexampleBall15_not_shellable : ¬ IsShellable 3 counterexampleBall15 :=
  fun h => counterexampleBall15_not_hochsterConstructible h.toHochster

/-- Every flat `G`-connection outside any single edge of `counterexampleBall15` is
gauge-cyclic. -/
theorem counterexampleBall15_every_single_edge_gauge_cyclic {G : Type*} [Group G]
    {u v : Fin 15} (huv : u ≠ v) {ω : Finset (Fin 15) → Finset (Fin 15) → G}
    (hω : IsFlatConnection (counterexampleBall15.faces \ {{u}, {v}, {u, v}}) ω) :
    IsGaugeCyclic (counterexampleBall15.faces \ {{u}, {v}, {u, v}}) ω :=
  single_edge_gauge_cyclic_of_typeIIGluing parentBall16_isCombinatorialThreeBall
    parentBall16_hochsterConstructible parentBall16_counterexampleBall15_typeIIGluing u v huv hω

/-- Counterexample to Lemma 2 of Hachimori (1999) via `parentBall16` and `counterexampleBall15`. -/
theorem hachimori_lemma2_counterexample :
    IsSimplicialBall 3 parentBall16 ∧ HasNoInteriorVertices 3 parentBall16 ∧
    IsShellable 3 parentBall16 ∧ IsConstructible 3 parentBall16 ∧
    IsTypeIIGluing parentBall16 counterexampleBall15 typeIIQuot 3 4 2 15 ∧
    IsSimplicialBall 3 counterexampleBall15 ∧ HasNoInteriorVertices 3 counterexampleBall15 ∧
    (∀ σ ∈ boundaryFacets 3 counterexampleBall15,
      CollapsesTo counterexampleBall15.faces ((boundary 3 counterexampleBall15).erase σ)) ∧
    ¬ IsConstructible 3 counterexampleBall15 :=
  ⟨parentBall16_isSimplicialBall, parentBall16_hasNoInteriorVertices, parentBall16_shellable,
   parentBall16_constructible, parentBall16_counterexampleBall15_typeIIGluing,
   counterexampleBall15_isSimplicialBall, counterexampleBall15_hasNoInteriorVertices,
   fun σ hσ => (counterexampleBall15_collapses_all_boundaryFacets σ hσ).1,
   counterexampleBall15_not_constructible⟩

/-- Negative answer to MathOverflow 516181 and Benedetti-Ziegler (2011, Remark 3.22). -/
theorem mathoverflow_516181_false :
    ¬ (∀ (n : ℕ) (B : FinSimplicialComplex (Fin n)),
      IsSimplicialBall 3 B → HasNoInteriorVertices 3 B →
      (∃ σ ∈ boundaryFacets 3 B, CollapsesTo B.faces ((boundary 3 B).erase σ)) →
      IsConstructible 3 B) := fun h =>
  have hσ : ({0, 1, 13} : Finset (Fin 15)) ∈ boundaryFacets 3 counterexampleBall15 :=
    o2 ▸ v8 (0 : Fin 15) 1 13 ▸ z4.mpr ⟨_, by decide, rfl⟩
  counterexampleBall15_not_constructible (h 15 counterexampleBall15
    counterexampleBall15_isSimplicialBall counterexampleBall15_hasNoInteriorVertices
    ⟨{0, 1, 13}, hσ, (counterexampleBall15_collapses_all_boundaryFacets _ hσ).1⟩)

/-- Non-constructible locally constructible `n`-vertex `3`-balls for all `n ≥ 15`. -/
theorem exists_nonconstructible_lc_three_ball_of_ge_fifteen (n : ℕ) (hn : 15 ≤ n) :
    ∃ B : FinSimplicialComplex (Fin n),
      vertices B = Finset.univ ∧ (B.faces.filter fun t => t.card = 4).card = n + 33 ∧
      IsSimplicialBall 3 B ∧ HasNoInteriorVertices 3 B ∧
      (∀ σ ∈ boundaryFacets 3 B, CollapsesTo B.faces ((boundary 3 B).erase σ)) ∧
      ¬ IsHochsterConstructible 3 B ∧ ¬ IsConstructible 3 B ∧ ¬ IsShellable 3 B := by
  have hm {K : FinSimplicialComplex (Fin 15)} (hB : boundaryFacets 3 K = q1 15 ak)
      (a b c : Fin 15) (h : ak.contains (m3 a.1 b.1 c.1) = true) :
      ({a, b, c} : Finset (Fin 15)) ∈ boundaryFacets 3 K :=
    hB ▸ v8 a b c ▸ z4.mpr ⟨_, List.mem_of_elem_eq_true h, rfl⟩
  have h1 := (Finset.mem_erase (b := {4, 5, 9})).mpr ⟨by decide, hm o2 2 4 5 rfl⟩
  have h2 := (Finset.mem_erase (b := {4, 5, 9})).mpr ⟨by decide, hm o2 2 4 9 rfl⟩
  have h3 := (Finset.mem_erase (b := {4, 5, 9})).mpr ⟨by decide, hm o2 5 9 14 rfl⟩
  have hfx := counterexampleBall15_fox_obstruction
  have hp3 := counterexampleBall15_isSimplicialBall.1; have hgl := gl
  have ham := b0 counterexampleBall15_isCombinatorialThreeBall
  have hni := counterexampleBall15_hasNoInteriorVertices; have hfv := counterexampleBall15_fVector
  have hcl := counterexampleBall15_collapses_all_boundaryFacets; have ht0 := hm o2 4 5 9 rfl
  generalize counterexampleBall15 = K0 at h1 h2 h3 hfx hp3 hgl ham hni hfv hcl ht0
  let hbase : a8 15 (by omega) :=
    { K := K0, pure3 := hp3, ballBd := hgl, amb := ham, noInt := hni, nfac := hfv.2.2.2.1,
      vtx := kl K0 hfv.1, a := 4, b := 5, c := 9, hab := by decide, hac := by decide,
      hbc := by decide, ha3 := by decide, hb3 := by decide, hc3 := by decide, ht₀ := ht0,
      bd2 := fun x hx y hy hxy => by
        rcases by simpa using hx with rfl | rfl | rfl <;>
          rcases by simpa using hy with rfl | rfl | rfl
        exacts [(hxy rfl).elim, ⟨_, h1, by decide⟩, ⟨_, h2, by decide⟩, ⟨_, h1, by decide⟩,
          (hxy rfl).elim, ⟨_, h3, by decide⟩, ⟨_, h2, by decide⟩, ⟨_, h3, by decide⟩,
          (hxy rfl).elim],
      allCol := fun σ hσ => (hcl σ hσ).1, ω := foxConnection, flat := hfx.2.2.2.2.2.2.1,
      bdTriv := hfx.2.2.2.2.2.2.2.1, notCyc := hfx.2.2.2.2.2.2.2.2 }
  obtain ⟨k, rfl⟩ : ∃ k, n = 15 + k := ⟨n - 15, by omega⟩
  let S : a8 (15 + k) (by omega) :=
    Nat.rec (motive := fun j => a8 (15 + j) (by omega)) hbase (fun _ => jm) k
  have hnc := je S; obtain ⟨φ, _⟩ := S.ballBd.2.2
  exact ⟨S.K, S.vtx, S.nfac, ⟨S.pure3, ⟨(Homeomorph.setCongr (sz S.K)).trans φ⟩⟩,
    S.noInt, S.allCol, hnc, fun h => hnc h.toHochster, fun h => hnc h.toHochster⟩

/-- Non-constructible locally constructible `d`-balls without interior vertices for all `d ≥ 3`. -/
theorem exists_nonconstructible_lc_ball_of_dim_ge_three (d : ℕ) (hd : 3 ≤ d) :
    ∃ B : FinSimplicialComplex (Fin (d + 12)),
      (B.faces.filter fun t => t.card = d + 1).card = 48 ∧
      IsSimplicialBall d B ∧ HasNoInteriorVertices d B ∧
      (∃ σ ∈ boundaryFacets d B, CollapsesTo B.faces ((boundary d B).erase σ)) ∧
      ¬ IsHochsterConstructible d B ∧ ¬ IsConstructible d B ∧ ¬ IsShellable d B := by
  have hiter : ∀ k : ℕ, ∃ (B : FinSimplicialComplex (Fin (k + 15))) (σ : Finset (Fin (k + 15))),
      IsSimplicialBall (k + 3) B ∧ HasNoInteriorVertices (k + 3) B ∧
      σ ∈ boundaryFacets (k + 3) B ∧ CollapsesTo B.faces ((boundary (k + 3) B).erase σ) ∧
      ¬ IsHochsterConstructible (k + 3) B ∧
      (B.faces.filter fun t => t.card = k + 4).card = 48 := fun k => by
    induction k with
    | zero =>
      have hσ : ({4, 5, 9} : Finset (Fin 15)) ∈ boundaryFacets 3 counterexampleBall15 :=
        o2 ▸ v8 (4 : Fin 15) 5 9 ▸ z4.mpr ⟨_, by decide, rfl⟩
      exact ⟨counterexampleBall15, {4, 5, 9}, counterexampleBall15_isSimplicialBall,
        counterexampleBall15_hasNoInteriorVertices, hσ,
        (counterexampleBall15_collapses_all_boundaryFacets _ hσ).1,
        counterexampleBall15_not_hochsterConstructible, counterexampleBall15_fVector.2.2.2.1⟩
    | succ k ih =>
      obtain ⟨B, σ, hb, hni, hσ, hc, hn, hf⟩ := ih
      obtain ⟨hb', hni', hσ', hc', hn', hf'⟩ := jd (by omega) B hb hni hσ hc hn
      exact (show k + 15 + 1 = k + 1 + 15 by omega) ▸
        ⟨ow B, insert (Fin.last (k + 15)) (σ.image Fin.castSucc),
          hb', hni', hσ', hc', hn', hf'.trans hf⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  obtain ⟨B, σ, hb, hni, hσ, hc, hn, hf⟩ := hiter k
  exact ⟨B, hf, hb, hni, ⟨σ, hσ, hc⟩, hn, fun h => hn h.toHochster, fun h => hn h.toHochster⟩

end Mathoverflow516181

end
