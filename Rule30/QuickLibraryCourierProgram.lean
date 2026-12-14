import Rule30.QuickLibraryCourierWatch

/-!
The literal program with arbitrary receiver data. The three input
sites can be prescribed independently of the entire half line below
the receiver. Comparing the two payload inputs changes just one
initial site. The first different command has a closed formula.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal

def hops (j r : Int) : Nat := (j-65-r).toNat / 13

def residue (j r : Int) : Distance := ⟨(j-65-r).toNat % 13,by omega⟩

def flight (j r : Int) (q : Bool) := 40+arrival (residue j r) q (hops j r)

def Program (x : Row) (j r : Int) (i l b : Bool) :=
  Seal.phase 0 j=64 ∧ r≤j-65 ∧ Upper r x (seed j i l b)

variable {x : Row} {j r : Int} {i l b : Bool}

theorem split (le : r≤j-65) : r=edge (j-65) (hops j r)-↑(residue j r).val := by
  unfold edge hops residue
  dsimp
  omega

theorem Program.literal (h : Program x j r i l b) : x (j+2)=i ∧ x (j+3)=l ∧ x (j+8)=b := by
  have le := h.2.1
  rw [h.2.2 _ (by omega),h.2.2 _ (by omega),h.2.2 _ (by omega)]
  exact Courier.literal j i l b

theorem Program.edit (h : Program x j r i l b) :
    Program (Seal.edit x (j+8)) j r i l (!b) := by
  refine ⟨h.1,h.2.1,fun v hv => ?_⟩
  rw [variant,Seal.edit,Seal.edit,h.2.2 _ hv]

theorem Program.begin (h : Program x j r i l b) :
    Drive (moving x 32) r 32 (j-52) (i || l) (send (i || l) b) :=
  ⟨_,(loaded h.1 i l b).first,above h.2.2 _⟩

theorem Program.start (h : Program x j r i l b) :
    Drive (moving x 40) r 40 (j-65) (command i l) b :=
  ⟨_,(loaded h.1 i l b).start,above h.2.2 _⟩

theorem Program.travel (h : Program x j r i l b) (k : Nat) :
    Drive (moving x (40+8*k)) r (40+8*k) (edge (j-65) k)
      (turn (command i l) k) (carry (command i l) b k) := by
  rw [moving_add]
  exact h.start.go k

theorem Program.record (h : Program x j r i l b) (k : Nat) (hk : k≤hops j r) :
    let q := turn (command i l) k
    let z := moving x (40+8*k)
    let v := edge (j-65) k
    z (v+2)=q ∧ z (v+3)=q ∧ z (slot v q)=carry (command i l) b k := by
  have d := split h.2.1
  have le : r≤edge (j-65) k := by unfold edge at *; omega
  exact ⟨((h.travel k).pair le).1,((h.travel k).pair le).2,(h.travel k).raw le⟩

private theorem below (le : r≤j-65) (x : Row) (s : Nat) (hs : s≤32) :
    ∀ v≤r, moving x s v=moving (Seal.edit x (j+8)) s v := by
  intro v hv
  apply before (j:=j+8) _ _ _ (by omega)
  intro w hw
  exact (if_neg (by omega) : Seal.edit x (j+8) w=x w).symm

theorem Program.compare (h : Program x j r i l b) :
    Transfer x (Seal.edit x (j+8)) r (flight j r (command i l)) (residue j r)
      (turn (command i l) (hops j r)) (carry (command i l) b (hops j r)) := by
  have le := h.2.1
  let y := Seal.edit x (j+8)
  have f : Match (moving x 32) (moving y 32) r 32 (j-52) (i || l) (send (i || l) b) := by
    refine ⟨h.begin,?_,below le x 32 (by decide)⟩
    rw [show (!send (i || l) b)=send (i || l) (!b) by cases (i || l) <;> cases b <;> rfl]
    exact h.edit.begin
  have a : Match (moving x 40) (moving y 40) r 40 (j-65) (command i l) b := by
    have z := f.next (by omega)
    rw [←moving_add,←moving_add,show j-52-13=j-65 by omega,
      show send (i || l) (send (i || l) b)=b by cases (i || l) <;> cases b <;> rfl] at z
    exact z
  have p := a.send (hops j r) (split le)
  refine ⟨?_,?_,fun s hs => ?_⟩
  · rw [Issued,flight,moving_add]
    exact p.issued
  · rw [Issued,flight,moving_add]
    exact p.other
  intro v hv
  by_cases e : s≤32
  · exact below le x s e v hv
  by_cases z : s<40
  · rw [show s=32+(s-32) by omega,moving_add,moving_add]
    exact f.quiet (by omega) _ (by omega) _ hv
  rw [show s=40+(s-40) by omega,moving_add,moving_add]
  exact p.preserved _ (by unfold flight at hs; omega) _ hv

/-- The comparison can instead begin at *any* previously written
    payload on the way. The command and delay are unchanged. -/
theorem Program.relay (h : Program x j r i l b) (k : Nat) (hk : k≤hops j r) :
    let q := turn (command i l) k
    let z := moving x (40+8*k)
    let v := edge (j-65) k
    let τ := flight j r (command i l) - (40+8*k)
    z (slot v q)=carry (command i l) b k ∧
    Transfer z (Seal.edit z (slot v q)) r τ (residue j r)
      (turn (command i l) (hops j r)) (carry (command i l) b (hops j r)) := by
  let q := command i l
  let m := hops j r-k
  have e : edge (edge (j-65) k) m=edge (j-65) (hops j r) := by unfold edge m; omega
  have a (q b : Bool) (n : Nat) :
      turn (turn q k) n=turn q (k+n) ∧ carry (turn q k) (carry q b k) n=carry q b (k+n) := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp only [Nat.add_succ,turn,carry,ih.1,ih.2,and_self]; exact ⟨rfl,rfl⟩
  have u := a q b m
  rw [show k+m=hops j r by unfold m; omega] at u
  have d := (h.travel k).intervention m (d:=residue j r) (by rw [e]; exact split h.2.1)
  change _ ∧ Transfer _ _ _ _ _ (turn (turn q k) m) (carry (turn q k) (carry q b k) m) at d
  unfold q at u
  rw [arrival,u.1,u.2] at d
  dsimp only
  rw [flight,arrival,show 40+(8*hops j r+delay (residue j r) (turn (command i l) (hops j r)))-
      (40+8*k)=8*m+delay (residue j r) (turn (command i l) (hops j r)) by unfold m; omega]
  exact d

end Rule30.Quick.Seven.Library.Courier
