import Rule30.QuickLibraryCourierWide

/-!
The full cone from each literal program to the wider invariant.
At tick 904 there have been 108 further moves of the short signal,
so the command and selected bit are back to their tick-40 values.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal Packet Plan.Packed

private def rail : Nat := 14*((2^1818-1)/511)

private def sourceWord (i l b : Bool) : Nat := join 1 1808 rail (join 1 10 (pattern i l b) rail)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem left_table (k : Fin 1808) : rail.testBit k.val=Seal.trace (64+16*1808+56*k.val) := by
  decide +revert +kernel

set_option maxRecDepth 10000 in
private theorem right_table (k : Fin 650) : rail.testBit k.val=Seal.trace (624+56*k.val) := by
  decide +revert +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem settle (i l b : Bool) :
    (Packet.evolve (sourceWord i l b) 904 >>> 339) % 2^321=code (command i l) b := by
  decide +revert +kernel

variable {x : Row} {r j : Int} {i l b : Bool}

private theorem cone (a : Seal.phase 0 j=64) (i l b : Bool) :
    Has (seed j i l b) (j-1808) 2468 (sourceWord i l b) := by
  have f : Has (seed j i l b) (j-1808) 1808 rail :=
    floor a (loaded a i l b).clear left_table
  have g : Has (seed j i l b) j 10 (pattern i l b) :=
    fun k hk => (loaded a i l b).raw k (by omega)
  have z : Has (seed j i l b) (j+↑(10:Nat)) 650 rail := by
    intro k hk
    rw [seed,if_neg (by omega),plate,field,show Seal.phase 0 (j+↑(10:Nat)+↑k)=
      (624+56*k)%72 by unfold Seal.phase at *; omega,trace_mod]
    exact right_table ⟨k,hk⟩
  refine f.append (m:=660) ?_
  rw [show j-1808+↑(1808:Nat)=j by omega]
  exact g.append z

set_option exponentiation.threshold 400 in
theorem settled (a : Seal.phase 0 j=64) (i l b : Bool) :
    Wide (moving (seed j i l b) 904) 904 (j-1469) (command i l) b := by
  have h := (loaded a i l b).start.go (4*27)
  rw [←moving_add,Nat.zero_add,(four _ b _).1,(four _ _ _).2,
    show edge (j-65) (4*27)=j-1469 by unfold edge; omega] at h
  refine ⟨h,fun k hk => ?_⟩
  rw [←settle,Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,Nat.testBit_shiftRight,
    (cone a i l b).after (m:=660) 904 (by decide) _ (by omega),moving,
    show j-1808+↑(904:Nat)+↑(339+k:Nat)=j-1469+↑k+↑(904:Nat) by omega]

/-- The computed payload at tick 32. -/
def origin (j : Int) (i l : Bool) := slot (j-52) (i || l)

def trial (j : Int) (i l b : Bool) := Seal.edit (moving (seed j i l b) 32) (origin j i l)

private def alternative (i l b : Bool) :=
  Packet.evolve (sourceWord i l b) 32 ^^^ (1 <<< (1756 + offset (i || l)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem turned (i l b : Bool) :
    (Packet.evolve (alternative i l b) 872 >>> 339) % 2^321=code (command i l) (!b) := by
  decide +revert +kernel

private theorem toggle {x : Row} {n v : Nat} (h : Has x j n v) (k : Nat) :
    Has (Seal.edit x (j+↑k)) j n (v ^^^ (1 <<< k)) := by
  intro i hi
  rw [Seal.edit,Nat.testBit_xor,Nat.testBit_shiftLeft,h _ hi]
  by_cases e : i=k
  · simp [e]
  by_cases a : i<k
  · simp [show ¬k≤i by omega,show (↑i:Int)≠↑k by omega]
  have z : (1 : Nat).testBit (i-k)=false := by
    rw [show 1=(2:Nat)^0 by decide,Nat.testBit_two_pow,decide_eq_false (by omega)]
  simp [z,show (↑i:Int)≠↑k by omega]

set_option exponentiation.threshold 400 in
theorem switched (a : Seal.phase 0 j=64) (i l b : Bool) :
    Wide (moving (trial j i l b) 872) 904 (j-1469) (command i l) (!b) := by
  have h := (loaded a i l b).first.edit.next.go (4*27)
  rw [←moving_add,(four _ b _).1,(four _ _ _).2,
    show edge (j-52-13) (4*27)=j-1469 by unfold edge; omega,
    show send (i || l) (!send (i || l) b)=(!b) by cases b <;> cases (i || l) <;> rfl] at h
  have g : Has (moving (seed j i l b) 32) (j-1808) 2404
      (Packet.evolve (sourceWord i l b) 32) := by
    intro k hk
    rw [(cone a i l b).after (m:=2404) 32 (by decide) k hk,moving,
      show j-1808+↑(32:Nat)+↑k=j-1808+↑k+↑(32:Nat) by omega]
  have v := toggle g (1756+offset (i || l))
  rw [show j-1808+↑(1756+offset (i || l):Nat)=origin j i l by unfold origin slot; omega] at v
  change Has (trial j i l b) (j-1808) 2404 (alternative i l b) at v
  refine ⟨h,fun k hk => ?_⟩
  rw [←turned,Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,Nat.testBit_shiftRight,
    v.after (m:=660) 872 (by decide) _ (by omega),moving,
    show j-1808+↑(872:Nat)+↑(339+k:Nat)=j-1469+↑k+↑(872:Nat) by omega]

/-- Keep the ordinary upper drive, allowing arbitrary data on the
    receiver and every lower ray. -/
def WideDrive (x : Row) (r : Int) (t : Nat) (j : Int) (q b : Bool) :=
  ∃ z, Wide z t j q b ∧ Upper r x z

private theorem add (q b : Bool) (k : Nat) : turn q (108+k)=turn q k ∧
    carry q b (108+k)=carry q b k := by
  induction k with
  | zero => exact four q b 27
  | succ k ih =>
    rw [show 108+(k+1)=108+k+1 by omega]
    simp only [turn,carry,ih.1,ih.2,and_self]

theorem Wide.rest {q : Bool} (h : Wide x 904 (j-1469) q b) (k : Nat) (le : 108≤k) :
    Wide (moving x (8*(k-108))) (40+8*k) (edge (j-65) k) (turn q k) (carry q b k) := by
  have a := h.go (k-108)
  have z := add q b (k-108)
  rw [Nat.add_sub_of_le le] at z
  rw [show 904+8*(k-108)=40+8*k by omega,
    show edge (j-1469) (k-108)=edge (j-65) k by unfold edge; omega,←z.1,←z.2] at a
  exact a

theorem Program.wide (h : Program x j r i l b) (k : Nat) (le : 108≤k) :
    WideDrive (moving x (40+8*k)) r (40+8*k) (edge (j-65) k)
      (turn (command i l) k) (carry (command i l) b k) := by
  have a := (settled h.1 i l b).rest k le
  rw [←moving_add,show 904+8*(k-108)=40+8*k by omega] at a
  exact ⟨_,a,above h.2.2 _⟩

end Rule30.Quick.Seven.Library.Courier
