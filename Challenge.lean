module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Mathoverflow516181

structure FinSimplicialComplex (V : Type*) where
  /-- The finite set of nonempty faces of the complex. -/
  faces : Finset (Finset V)
  /-- Every face of the complex is nonempty. -/
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  /-- Every nonempty subset of a face is again a face. -/
  down_closed : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces

def vertices {V : Type*} [DecidableEq V] (K : FinSimplicialComplex V) : Finset V :=
  K.faces.biUnion id

def IsFacet {V : Type*} (K : FinSimplicialComplex V) (s : Finset V) : Prop :=
  s ∈ K.faces ∧ ∀ t ∈ K.faces, s ⊆ t → s = t

def IsPure {V : Type*} (d : ℕ) (K : FinSimplicialComplex V) : Prop :=
  K.faces.Nonempty ∧ ∀ s, IsFacet K s → s.card = d + 1

def geomRealization {V : Type*} (K : FinSimplicialComplex V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∃ s ∈ K.faces, (∀ v, x v ≠ 0 → v ∈ s) ∧ ∑ v ∈ s, x v = 1}

def IsSimplicialBall {V : Type*} (d : ℕ) (K : FinSimplicialComplex V) : Prop :=
  IsPure d K ∧ Nonempty (geomRealization K ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

def boundaryFacets {V : Type*} [DecidableEq V] (d : ℕ)
    (K : FinSimplicialComplex V) : Finset (Finset V) :=
  K.faces.filter fun s => s.card = d ∧ (K.faces.filter fun t => t.card = d + 1 ∧ s ⊆ t).card = 1

def boundary {V : Type*} [DecidableEq V] (d : ℕ)
    (K : FinSimplicialComplex V) : Finset (Finset V) :=
  K.faces.filter fun s => ∃ t ∈ boundaryFacets d K, s ⊆ t

def HasNoInteriorVertices {V : Type*} [DecidableEq V] (d : ℕ)
    (K : FinSimplicialComplex V) : Prop :=
  ∀ v ∈ vertices K, ({v} : Finset V) ∈ boundary d K

def ElemCollapse {V : Type*} [DecidableEq V] (C C' : Finset (Finset V)) : Prop :=
  ∃ σ ∈ C, ∃ τ ∈ C, σ ⊂ τ ∧ τ.card = σ.card + 1 ∧ (∀ ρ ∈ C, σ ⊂ ρ → ρ = τ) ∧
    C' = (C.erase τ).erase σ

def CollapsesTo {V : Type*} [DecidableEq V] (C D : Finset (Finset V)) : Prop :=
  Relation.ReflTransGen ElemCollapse C D

inductive IsConstructibleFaces {V : Type*} [DecidableEq V] : ℕ → Finset (Finset V) → Prop
  | simplex {d : ℕ} (s : Finset V) : s.card = d + 1 → IsConstructibleFaces d (s.powerset.erase ∅)
  | union {d : ℕ} {C₁ C₂ : Finset (Finset V)} :
      IsConstructibleFaces (d + 1) C₁ → IsConstructibleFaces (d + 1) C₂ →
      IsConstructibleFaces d (C₁ ∩ C₂) → IsConstructibleFaces (d + 1) (C₁ ∪ C₂)

def IsConstructible {V : Type*} [DecidableEq V] (d : ℕ) (K : FinSimplicialComplex V) : Prop :=
  IsConstructibleFaces d K.faces

inductive IsHochsterConstructibleFaces {V : Type*} [DecidableEq V] : ℕ → Finset (Finset V) → Prop
  | simplex {d : ℕ} (s : Finset V) :
      s.card = d + 1 → IsHochsterConstructibleFaces d (s.powerset.erase ∅)
  | union_zero {C₁ C₂ : Finset (Finset V)} :
      IsHochsterConstructibleFaces 0 C₁ → IsHochsterConstructibleFaces 0 C₂ →
      Disjoint C₁ C₂ → IsHochsterConstructibleFaces 0 (C₁ ∪ C₂)
  | union_succ {d : ℕ} {C₁ C₂ : Finset (Finset V)} :
      IsHochsterConstructibleFaces (d + 1) C₁ → IsHochsterConstructibleFaces (d + 1) C₂ →
      IsHochsterConstructibleFaces d (C₁ ∩ C₂) → IsHochsterConstructibleFaces (d + 1) (C₁ ∪ C₂)

def IsHochsterConstructible {V : Type*} [DecidableEq V] (d : ℕ)
    (K : FinSimplicialComplex V) : Prop :=
  IsHochsterConstructibleFaces d K.faces

inductive IsShellableFaces {V : Type*} [DecidableEq V] : ℕ → Finset (Finset V) → Prop
  | simplex {d : ℕ} (s : Finset V) : s.card = d + 1 → IsShellableFaces d (s.powerset.erase ∅)
  | add_zero {C₁ : Finset (Finset V)} (v : V) :
      IsShellableFaces 0 C₁ → ({v} : Finset V) ∉ C₁ →
      IsShellableFaces 0 (C₁ ∪ ({v} : Finset V).powerset.erase ∅)
  | add_succ {d : ℕ} {C₁ : Finset (Finset V)} (s : Finset V) :
      IsShellableFaces (d + 1) C₁ → s.card = d + 2 →
      IsShellableFaces d (C₁ ∩ (s.powerset.erase ∅)) →
      IsShellableFaces (d + 1) (C₁ ∪ (s.powerset.erase ∅))

def IsShellable {V : Type*} [DecidableEq V] (d : ℕ) (K : FinSimplicialComplex V) : Prop :=
  IsShellableFaces d K.faces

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

def IsFlatConnection {V G : Type*} [Group G]
    (X : Finset (Finset V)) (ω : Finset V → Finset V → G) : Prop :=
  (∀ σ ∈ X, ω σ σ = 1) ∧ ∀ σ ∈ X, ∀ τ ∈ X, ∀ ρ ∈ X, σ ⊆ τ → τ ⊆ ρ → ω σ τ * ω τ ρ = ω σ ρ

def InGauge {V G : Type*} [Group G] (X : Finset (Finset V))
    (ω : Finset V → Finset V → G) (H : Subgroup G) (g : Finset V → G) : Prop :=
  ∀ σ ∈ X, ∀ τ ∈ X, σ ⊆ τ → (g σ)⁻¹ * ω σ τ * g τ ∈ H

def IsGaugeTrivial {V G : Type*} [Group G] (X : Finset (Finset V))
    (ω : Finset V → Finset V → G) : Prop :=
  ∃ g : Finset V → G, InGauge X ω ⊥ g

def IsGaugeCyclic {V G : Type*} [Group G] (X : Finset (Finset V))
    (ω : Finset V → Finset V → G) : Prop :=
  ∃ (γ : G) (g : Finset V → G), InGauge X ω (Subgroup.zpowers γ) g

def triangleCycleFaces {V : Type*} [DecidableEq V] (u v w : V) : Finset (Finset V) :=
  {{u}, {v}, {w}, {u, v}, {v, w}, {w, u}}

theorem IsConstructibleFaces.toHochster {V : Type*} [DecidableEq V] {d : ℕ}
    {C : Finset (Finset V)} (h : IsConstructibleFaces d C) : IsHochsterConstructibleFaces d C := by
  sorry

theorem IsConstructible.toHochster {V : Type*} [DecidableEq V] {d : ℕ}
    {K : FinSimplicialComplex V} (h : IsConstructible d K) : IsHochsterConstructible d K := by
  sorry

theorem IsShellableFaces.toHochster {V : Type*} [DecidableEq V] {d : ℕ}
    {C : Finset (Finset V)} (h : IsShellableFaces d C) : IsHochsterConstructibleFaces d C := by
  sorry

theorem IsShellable.toHochster {V : Type*} [DecidableEq V] {d : ℕ}
    {K : FinSimplicialComplex V} (h : IsShellable d K) : IsHochsterConstructible d K := by
  sorry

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

theorem three_edge_cycle_gauge_cyclic_of_hochsterConstructible {V G : Type*} [DecidableEq V]
    [Group G] {B : FinSimplicialComplex V} (hball : IsCombinatorialThreeBall B)
    (hC : IsHochsterConstructible 3 B) {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    {ω : Finset V → Finset V → G} (hω : IsFlatConnection (B.faces \ triangleCycleFaces u v w) ω)
    (hbd : IsGaugeTrivial (boundary 3 B \ triangleCycleFaces u v w) ω) :
    IsGaugeCyclic (B.faces \ triangleCycleFaces u v w) ω := by
  sorry

theorem single_edge_gauge_cyclic_of_typeIIGluing {V W G : Type*} [DecidableEq V] [DecidableEq W]
    [Group G] {K' : FinSimplicialComplex V} {K : FinSimplicialComplex W}
    {q : V → W} {a b r₁ r₂ : V} (hball : IsCombinatorialThreeBall K')
    (hC' : IsHochsterConstructible 3 K') (hglue : IsTypeIIGluing K' K q a b r₁ r₂)
    (x y : W) (hxy : x ≠ y) {ω : Finset W → Finset W → G}
    (hω : IsFlatConnection (K.faces \ {{x}, {y}, {x, y}}) ω) :
    IsGaugeCyclic (K.faces \ {{x}, {y}, {x, y}}) ω := by
  sorry

section
open Finset Relation

theorem constructible_of_simplicialBall_dim_one {V : Type*} [DecidableEq V]
    {K : FinSimplicialComplex V} (hball : IsSimplicialBall 1 K) :
    IsShellable 1 K ∧ IsConstructible 1 K := by
  sorry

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

theorem constructible_of_lc_two_ball_no_interior_vertices {V : Type*} [DecidableEq V]
    {K : FinSimplicialComplex V} (hball : IsCombinatorialTwoBall K)
    (hnoInt : HasNoInteriorVertices 2 K)
    (hcol : ∃ σ ∈ boundaryFacets 2 K, CollapsesTo K.faces ((boundary 2 K).erase σ)) :
    IsShellable 2 K ∧ IsConstructible 2 K := by
  sorry

end

open Classical in
noncomputable def parentFacets16 : Finset (Finset (Fin 16)) :=
  (([(0,3,4,10),(0,3,4,12),(0,4,5,12),(0,5,6,12),(0,6,7,12),(0,7,8,12),(0,8,9,12),(0,2,7,8),
  (0,2,6,7),(0,2,6,8),(0,5,6,8),(0,5,8,9),(0,4,5,9),(0,4,9,10),(0,9,10,12),(0,10,11,12),(1,3,4,12),
  (1,4,5,12),(1,5,6,12),(1,6,7,12),(1,7,8,12),(1,8,9,12),(1,9,10,12),(1,10,11,12),(1,3,4,15),
  (1,4,5,15),(1,3,12,15),(1,11,12,15),(1,5,11,15),(1,5,6,11),(1,6,10,11),(1,6,9,10),(1,6,7,9),
  (2,6,7,9),(2,6,9,10),(2,4,9,10),(2,3,4,10),(5,8,9,13),(5,6,8,13),(5,6,11,13),(1,8,9,13),
  (6,10,11,13),(0,10,11,13),(5,9,13,14),(5,11,13,14),(0,11,13,14),(1,9,13,14),(0,1,13,14)] :
    List (Fin 16 × Fin 16 × Fin 16 × Fin 16)).map fun q => {q.1, q.2.1, q.2.2.1, q.2.2.2}).toFinset

open Classical in
noncomputable def counterexampleFacets15 : Finset (Finset (Fin 15)) :=
  (([(0,3,4,10),(0,3,4,12),(0,4,5,12),(0,5,6,12),(0,6,7,12),(0,7,8,12),(0,8,9,12),(0,2,7,8),
  (0,2,6,7),(0,2,6,8),(0,5,6,8),(0,5,8,9),(0,4,5,9),(0,4,9,10),(0,9,10,12),(0,10,11,12),(1,3,4,12),
  (1,4,5,12),(1,5,6,12),(1,6,7,12),(1,7,8,12),(1,8,9,12),(1,9,10,12),(1,10,11,12),(1,2,3,4),
  (1,2,4,5),(1,2,3,12),(1,2,11,12),(1,2,5,11),(1,5,6,11),(1,6,10,11),(1,6,9,10),(1,6,7,9),(2,6,7,9),
  (2,6,9,10),(2,4,9,10),(2,3,4,10),(5,8,9,13),(5,6,8,13),(5,6,11,13),(1,8,9,13),(6,10,11,13),
  (0,10,11,13),(5,9,13,14),(5,11,13,14),(0,11,13,14),(1,9,13,14),(0,1,13,14)] :
    List (Fin 15 × Fin 15 × Fin 15 × Fin 15)).map fun q => {q.1, q.2.1, q.2.2.1, q.2.2.2}).toFinset

noncomputable def parentBall16 : FinSimplicialComplex (Fin 16) :=
  { faces := parentFacets16.biUnion fun t => t.powerset.erase ∅
    nonempty_of_mem := fun _ hs => Finset.nonempty_iff_ne_empty.mpr
      (Finset.mem_erase.mp (Finset.mem_biUnion.mp hs).choose_spec.2).1
    down_closed := fun _ hs _ hrs hr => let ⟨t, ht, h⟩ := Finset.mem_biUnion.mp hs
      Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_erase.mpr ⟨hr.ne_empty,
        Finset.mem_powerset.mpr (hrs.trans (Finset.mem_powerset.mp (Finset.mem_erase.mp h).2))⟩⟩ }

noncomputable def counterexampleBall15 : FinSimplicialComplex (Fin 15) :=
  { faces := counterexampleFacets15.biUnion fun t => t.powerset.erase ∅
    nonempty_of_mem := fun _ hs => Finset.nonempty_iff_ne_empty.mpr
      (Finset.mem_erase.mp (Finset.mem_biUnion.mp hs).choose_spec.2).1
    down_closed := fun _ hs _ hrs hr => let ⟨t, ht, h⟩ := Finset.mem_biUnion.mp hs
      Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_erase.mpr ⟨hr.ne_empty,
        Finset.mem_powerset.mpr (hrs.trans (Finset.mem_powerset.mp (Finset.mem_erase.mp h).2))⟩⟩ }

def typeIIQuot (i : Fin 16) : Fin 15 := if h : i.1 < 15 then ⟨i.1, h⟩ else 2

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

def foxAnchor (σ : Finset (Fin 15)) : Fin 15 := ((σ.filter fun i : Fin 15 => 3 ≤ i.1).min).getD 3

def foxConnection (σ τ : Finset (Fin 15)) : Equiv.Perm (Fin 3) :=
  foxEdgePerm (foxAnchor σ) (foxAnchor τ)

section
open Finset

theorem parentBall16_counterexampleBall15_typeIIGluing :
    IsTypeIIGluing parentBall16 counterexampleBall15 typeIIQuot 3 4 2 15 := by
  sorry

theorem counterexampleBall15_isSimplicialBall : IsSimplicialBall 3 counterexampleBall15 := by
  sorry

theorem parentBall16_fVector :
    (parentBall16.faces.filter fun s => s.card = 1).card = 16 ∧
    (parentBall16.faces.filter fun s => s.card = 2).card = 77 ∧
    (parentBall16.faces.filter fun s => s.card = 3).card = 110 ∧
    (parentBall16.faces.filter fun s => s.card = 4).card = 48 ∧
    ((boundary 3 parentBall16).filter fun s => s.card = 1).card = 16 ∧
    ((boundary 3 parentBall16).filter fun s => s.card = 2).card = 42 ∧
    ((boundary 3 parentBall16).filter fun s => s.card = 3).card = 28 := by
  sorry

theorem counterexampleBall15_fVector :
    (counterexampleBall15.faces.filter fun s => s.card = 1).card = 15 ∧
    (counterexampleBall15.faces.filter fun s => s.card = 2).card = 75 ∧
    (counterexampleBall15.faces.filter fun s => s.card = 3).card = 109 ∧
    (counterexampleBall15.faces.filter fun s => s.card = 4).card = 48 ∧
    ((boundary 3 counterexampleBall15).filter fun s => s.card = 1).card = 15 ∧
    ((boundary 3 counterexampleBall15).filter fun s => s.card = 2).card = 39 ∧
    ((boundary 3 counterexampleBall15).filter fun s => s.card = 3).card = 26 := by
  sorry

theorem parentBall16_hasNoInteriorVertices : HasNoInteriorVertices 3 parentBall16 := by
  sorry

theorem counterexampleBall15_hasNoInteriorVertices :
    HasNoInteriorVertices 3 counterexampleBall15 := by
  sorry

theorem parentBall16_shellable : IsShellable 3 parentBall16 := by
  sorry

theorem parentBall16_constructible : IsConstructible 3 parentBall16 := by
  sorry

theorem parentBall16_hochsterConstructible : IsHochsterConstructible 3 parentBall16 := by
  sorry

theorem parentBall16_isSimplicialBall : IsSimplicialBall 3 parentBall16 := by
  sorry

theorem parentBall16_isCombinatorialThreeBall : IsCombinatorialThreeBall parentBall16 := by
  sorry

theorem counterexampleBall15_isCombinatorialThreeBall :
    IsCombinatorialThreeBall counterexampleBall15 := by
  sorry

theorem counterexampleBall15_collapses_all_boundaryFacets :
    ∀ σ ∈ boundaryFacets 3 counterexampleBall15,
      CollapsesTo counterexampleBall15.faces ((boundary 3 counterexampleBall15).erase σ) ∧
      ∀ τ ⊂ σ, τ.Nonempty → τ ∈ (boundary 3 counterexampleBall15).erase σ := by
  sorry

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
  sorry

end

theorem counterexampleBall15_not_hochsterConstructible :
    ¬ IsHochsterConstructible 3 counterexampleBall15 := by
  sorry

theorem counterexampleBall15_not_constructible : ¬ IsConstructible 3 counterexampleBall15 := by
  sorry

theorem counterexampleBall15_not_shellable : ¬ IsShellable 3 counterexampleBall15 := by
  sorry

theorem counterexampleBall15_every_single_edge_gauge_cyclic {G : Type*} [Group G]
    {u v : Fin 15} (huv : u ≠ v) {ω : Finset (Fin 15) → Finset (Fin 15) → G}
    (hω : IsFlatConnection (counterexampleBall15.faces \ {{u}, {v}, {u, v}}) ω) :
    IsGaugeCyclic (counterexampleBall15.faces \ {{u}, {v}, {u, v}}) ω := by
  sorry

theorem hachimori_lemma2_counterexample :
    IsSimplicialBall 3 parentBall16 ∧ HasNoInteriorVertices 3 parentBall16 ∧
    IsShellable 3 parentBall16 ∧ IsConstructible 3 parentBall16 ∧
    IsTypeIIGluing parentBall16 counterexampleBall15 typeIIQuot 3 4 2 15 ∧
    IsSimplicialBall 3 counterexampleBall15 ∧ HasNoInteriorVertices 3 counterexampleBall15 ∧
    (∀ σ ∈ boundaryFacets 3 counterexampleBall15,
      CollapsesTo counterexampleBall15.faces ((boundary 3 counterexampleBall15).erase σ)) ∧
    ¬ IsConstructible 3 counterexampleBall15 := by
  sorry

theorem mathoverflow_516181_false :
    ¬ (∀ (n : ℕ) (B : FinSimplicialComplex (Fin n)),
      IsSimplicialBall 3 B → HasNoInteriorVertices 3 B →
      (∃ σ ∈ boundaryFacets 3 B, CollapsesTo B.faces ((boundary 3 B).erase σ)) →
      IsConstructible 3 B) := by
  sorry

theorem exists_nonconstructible_lc_three_ball_of_ge_fifteen (n : ℕ) (hn : 15 ≤ n) :
    ∃ B : FinSimplicialComplex (Fin n),
      vertices B = Finset.univ ∧ (B.faces.filter fun t => t.card = 4).card = n + 33 ∧
      IsSimplicialBall 3 B ∧ HasNoInteriorVertices 3 B ∧
      (∀ σ ∈ boundaryFacets 3 B, CollapsesTo B.faces ((boundary 3 B).erase σ)) ∧
      ¬ IsHochsterConstructible 3 B ∧ ¬ IsConstructible 3 B ∧ ¬ IsShellable 3 B := by
  sorry

theorem exists_nonconstructible_lc_ball_of_dim_ge_three (d : ℕ) (hd : 3 ≤ d) :
    ∃ B : FinSimplicialComplex (Fin (d + 12)),
      (B.faces.filter fun t => t.card = d + 1).card = 48 ∧
      IsSimplicialBall d B ∧ HasNoInteriorVertices d B ∧
      (∃ σ ∈ boundaryFacets d B, CollapsesTo B.faces ((boundary d B).erase σ)) ∧
      ¬ IsHochsterConstructible d B ∧ ¬ IsConstructible d B ∧ ¬ IsShellable d B := by
  sorry

end Mathoverflow516181

end
