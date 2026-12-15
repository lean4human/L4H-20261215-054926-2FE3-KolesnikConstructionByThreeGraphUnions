import Mathlib

def fills {V : Type} (r : ℕ) (G H : SimpleGraph V) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
    (∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
    ∃ S : Finset V, S.card = r ∧ x ∈ S ∧ y ∈ S ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v

def minimalSat {V : Type} [Fintype V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  Relation.ReflTransGen (fills r) G ⊤ ∧
    G.edgeSet.ncard = (r-2)*Fintype.card V - Nat.choose (r-1) 2

inductive TripleBuild {n : ℕ} : Set (Fin n) → Set (Sym2 (Fin n)) → Prop
  | edge (x y : Fin n) (h : x ≠ y) : TripleBuild {x,y} {s(x,y)}
  | join {A B C : Set (Fin n)} {E F H : Set (Sym2 (Fin n))}
      (x y z : Fin n) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
      (ab : A ∩ B = {x}) (bc : B ∩ C = {y}) (ca : C ∩ A = {z})
      (a : TripleBuild A E) (b : TripleBuild B F) (c : TripleBuild C H) :
      TripleBuild (A ∪ B ∪ C) (E ∪ F ∪ H)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), minimalSat 4 G →
    TripleBuild Set.univ G.edgeSet