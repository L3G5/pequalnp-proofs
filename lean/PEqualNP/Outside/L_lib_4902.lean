import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_4902.Certificate


def bit (k : Nat) (b : Bool) : ZMod k := if b then 1 else 0

def InHull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  @Finset.filter _ (fun x => InHull k R x) (fun x => Classical.propDecidable _) Finset.univ


theorem unequal {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool)
    (hx : InHull k R x) (hout : x ∉ R) : hull k R ≠ R := by
  classical
  intro heq
  have hx' : x ∈ hull k R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  rw [heq] at hx'
  exact hout hx'
def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 10, 18, 25, 26, 27, 28, 29, 30, 33, 34, 35, 45, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 82, 92, 93, 94, 97, 98, 99, 100, 101, 102, 109, 117, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
def outside : Fin 7 → Bool := ![false, false, false, false, false, false, false]
def coeff (p : Fin 7 → Bool) : ZMod 2 := if p = ![true, false, false, false, false, false, false] then 1 else if p = ![false, true, false, false, false, false, false] then 1 else if p = ![true, true, false, false, false, false, false] then 1 else 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem linear_combination :
    (∑ p ∈ rel, coeff p) = 1 ∧ ∀ i, (∑ p ∈ rel, coeff p * (if p i then 1 else 0 : ZMod 2)) =
      (if outside i then 1 else 0 : ZMod 2) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem outside_rel : outside ∉ rel := by decide +kernel
end PEqualNP.Outside.L_lib_4902.Certificate
open PEqualNP.Outside.L_lib_4902.Certificate in
theorem PEqualNP.Outside.L_lib_4902 : 
  ¬ (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 10, 18, 25, 26, 27, 28, 29, 30, 33, 34, 35, 45, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 82, 92, 93, 94, 97, 98, 99, 100, 101, 102, 109, 117, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 2 rel) :=
  Ne.symm (unequal (k := 2) rel outside ⟨coeff,linear_combination⟩ outside_rel)
