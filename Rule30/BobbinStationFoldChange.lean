import Rule30.BobbinStationFoldTrace

/-!
A diagnostic write to a later copy. The rightmost changed record
controls both the next data sample and the complemented input to a
NAND. At all subsequent crossings the same ray reaches the detector's
western edge. The ordinary trajectory has no interventions.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold
open Flight (span site)
open Array (read moment times store slot address instant Earliest)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 200000

def image (m n k : Nat) (s : List Bool) (p q : Bool) :=
  run (input m n s p q) (instant m k s)
def compare (m n k : Nat) (s : List Bool) (p q : Bool) (mask : Nat → Bool) :=
  Array.experiment (input m n s p q) (Array.patch m n k s (image m n k s p q) mask) (instant m k s)

variable (m n k r : Nat) (s : List Bool) (p q : Bool)
variable {i : Nat} {y : Row}

theorem fresh (hi : i<s.length) : input m n s p q (address m n k s i)=false := by
  have b := Array.bounds s hi
  exact (installed m n s p q).2 _ (by unfold address site;omega)

theorem before
    (diff : Rightmost (image m n k s p q) y (address m n k s i)) :
    let x := input m n s p q
    let f := Array.experiment x y (instant m k s)
    ∀ t<Array.check m n i, detector.fires (f t) ↔ detector.fires (run x t) := by
  have e := Array.joined m n k s i
  intro x f t ht
  by_cases c : t<instant m k s
  · simp only [f,x,Array.experiment,if_pos c]
  apply identical
  intro j lo _
  have d := diff.after (t-instant m k s)
  rw [image,←run_add,Nat.add_sub_of_le (by omega)] at d
  rw [show f t=run y (t-instant m k s) by simp only [f,Array.experiment,if_neg c]]
  exact (d.2 _ (by omega)).symm

theorem later (bound : Array.depth s≤m) (lt : k<r) {x : Row}
    (diff : Rightmost x y (address m n k s i)) (δ : Nat) :
    let z := input m n s p q
    Rightmost (Array.experiment z x (instant m k s) (Array.check m r i+δ))
      (Array.experiment z y (instant m k s) (Array.check m r i+δ)) (site m n r (-272+↑δ)) := by
  let u := Array.check m r i+δ
  have a : instant m k s≤u := by
    have b := Array.before m r k s bound lt
    unfold u Array.check
    omega
  have e : address m n k s i+↑(u-instant m k s:Nat)=site m n r (-272+↑δ) := by
    unfold u at *
    unfold address site Array.slot Array.check instant at *
    omega
  have h := diff.after (u-instant m k s)
  rw [e] at h
  simpa only [Array.experiment,if_neg (Nat.not_lt.mpr a),u] using h

theorem shiftedRecord (mask : Nat → Bool) (bound : Array.depth s≤m) (lt : k<r)
    (a : Earliest s mask i) (δ : Nat) :
    let y := compare m n k s p q mask
    Rightmost (copy m n r s p q (read i+δ))
      (fun j => y (Array.check m r i+δ) (site m n r j)) (-272+↑δ) := by
  have h := later m n k r s p q bound lt (Array.difference m n k s (image m n k s p q) mask a) δ
  have e : Array.experiment (input m n s p q) (image m n k s p q) (instant m k s)=
      run (input m n s p q) := by
    funext t
    rw [Array.experiment]
    split
    · rfl
    rw [image,←run_add,Nat.add_sub_of_le (by omega)]
  dsimp only at h
  rw [e] at h
  constructor
  · simpa only [copy,Array.check,compare,Nat.add_assoc] using h.1
  intro j hj
  have g := h.2 (site m n r j) (by unfold site;omega)
  simpa only [copy,Array.check,compare,Nat.add_assoc] using g

private theorem opposite {x y : Row} {j : Int} {b : Bool}
    (d : Rightmost x y j) (e : x j=b) : y j=(!b) := by
  have t := d.1
  rw [e] at t
  cases v : y j <;> cases b <;> simp_all

theorem rerouted (mask : Nat → Bool) (bound : Array.depth s≤m) (lt : k<r)
    (a : Earliest s mask i) :
    let y := compare m n k s p q mask
    y (Array.check m r i) (site m n r (-272))=s[i]'a.1 ∧
    y (Array.check m r i+272) (site m n r 0)=(!(s[i]'a.1)) := by
  obtain ⟨u,v,_⟩ := record m n r s p q bound a.1
  have d := shiftedRecord m n k r s p q mask bound lt a
  have a0 := d 0
  have a1 := d 272
  simp only [Nat.add_zero,show (-272:Int)+↑(0:Nat)= -272 by decide] at a0
  simp only [show (-272:Int)+↑(272:Nat)=0 by decide] at a1
  have aa := opposite a0 u
  have ab := opposite a1 v
  rw [Bool.not_not] at aa
  exact ⟨aa,ab⟩

end Rule30.Quad.Command.BobbinStation.Bank.Fold
