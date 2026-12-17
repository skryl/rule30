import Rule30.BobbinStationArrayChange

/-!
Arbitrary subsets can be changed simultaneously at one tick. On the
silent run the first changed record determines the first report
exactly. The selected left edge is reached by a physical difference
propagating to the right at one site per tick.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array
open Flight (span site)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def patch (m n k : Nat) (s : List Bool) (x : Row) (mask : Nat → Bool) : Row := fun i =>
  let j := ((address m n k s 0-i)/1360).toNat
  if j<s.length ∧ i=address m n k s j ∧ mask j=true then !(x i) else x i

def Earliest (s : List Bool) (mask : Nat → Bool) (i : Nat) :=
  i<s.length ∧ mask i=true ∧ ∀ j<i, mask j=false

def compare (m n k : Nat) (s : List Bool) (p q : Bool) (mask : Nat → Bool) :=
  experiment (input m n s p q) (patch m n k s (image m n k s p q) mask) (instant m k s)

variable (m n k : Nat) (s : List Bool) (p q : Bool) (x : Row) (mask : Nat → Bool)
variable {i : Nat}

theorem setting (hi : i<s.length) :
    patch m n k s x mask (address m n k s i)=(x (address m n k s i) ^^ mask i) := by
  have a : ((address m n k s 0-address m n k s i)/1360).toNat=i := by
    rw [ordered]
    omega
  simp only [patch,a,hi,true_and]
  cases mask i <;> cases x (address m n k s i) <;> rfl

theorem other (j : Int) (h : ∀ i<s.length, j≠address m n k s i) :
    patch m n k s x mask j=x j := by
  unfold patch
  simp only
  split
  · rename_i z
    exact False.elim (h _ z.1 z.2.1)
  rfl

theorem difference (a : Earliest s mask i) :
    Rightmost x (patch m n k s x mask) (address m n k s i) := by
  constructor
  · rw [setting m n k s x mask a.1,a.2.1]
    cases x (address m n k s i) <;> decide
  intro j gt
  let d := ((address m n k s 0-j)/1360).toNat
  have e : ¬ (d<s.length ∧ j=address m n k s d ∧ mask d=true) := by
    rintro ⟨_,b,h⟩
    have z := ordered m n k s d i
    have l : d<i := by omega
    rw [a.2.2 d l] at h
    contradiction
  rw [patch]
  exact (if_neg e).symm

theorem redirected (bound : depth s≤m) (lt : k<n) (a : Earliest s mask i) :
    (∀ t<check m n i, detector.fires (compare m n k s p q mask t) ↔
      detector.fires (run (input m n s p q) t)) ∧
    (detector.fires (compare m n k s p q mask (check m n i)) ↔
      ¬detector.fires (run (input m n s p q) (check m n i))) := by
  have h := changed m n k s p q bound lt a.1 (difference m n k s _ mask a)
  rw [ordinaryTest m n s p q a.1]
  exact ⟨h.1,h.2.trans (by simp)⟩

theorem silent (len : Nat) (bound : depth (List.replicate len false)≤m) (t : Nat) :
    ¬detector.fires (run (input m n (List.replicate len false) false false) t) := by
  rw [stationary m n _ _ _ bound,hit]
  simp only [Bool.false_and,Bool.false_eq_true,and_false,false_or]
  rintro ⟨_,j,h,_⟩
  rw [List.getElem?_replicate] at h
  split at h <;> contradiction

theorem firstReport (len : Nat) (bound : depth (List.replicate len false)≤m)
    (lt : k<n) (a : Earliest (List.replicate len false) mask i) :
    let f := compare m n k (List.replicate len false) false false mask
    detector.fires (f (check m n i)) ∧ ∀ t<check m n i, ¬detector.fires (f t) := by
  have h := redirected m n k _ false false mask bound lt a
  exact ⟨h.2.mpr (silent m n len bound _),fun t l e =>
    silent m n len bound _ ((h.1 t l).mp e)⟩

theorem one (hi : i<s.length) :
    Earliest s (fun j => decide (j=i)) i :=
  ⟨hi,decide_eq_true rfl,fun _ h => decide_eq_false (by omega)⟩

end Rule30.Quad.Command.BobbinStation.Bank.Array
