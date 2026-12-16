import Rule30.DoubleRelayBobbinTrackSoloFenceReefCases

/-! An indefinitely reusable two-bit register in the wake of one period-15 cap. Each transition is checked on all eight assignments of the next three free sites. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
open Packet Reply

def load (q b : Bool) : Nat :=
  if q then if b then 0x6da4 else 0x4da4 else if b then 0x6fa4 else 0x4fa4

def state (q b : Bool) : Nat :=
  if q then if b then 0x2fa4 else 0xfa4 else if b then 0x45a4 else 0x5a4

def store (x : Row) (d : Int) (v : Bool) : Row :=
  fun i => if i=d then v else x i

structure Held (x : Row) (d : Int) (w : Nat) : Prop where
  front : Front x d true
  packet : Has x d 15 w

abbrev Start (x : Row) (d : Int) (q b : Bool) := Held x d (load q b)
abbrev Ready (x : Row) (d : Int) (q b : Bool) := Held x d (state q b)

variable {x : Row} {d : Int} {q b : Bool} {w v : Nat}

theorem Held.given (u : ∀i<d,x i=stock (i-d)) (p : Has x d 15 w)
    (c : w%8=4) : Held x d w := by
  have m (j : Nat) (e : j<3) : x (d+j)=(4:Nat).testBit j := by
    rw [←p j (by omega),←c,show 8=2^3 by decide,Nat.testBit_mod_two_pow,
        decide_eq_true e,Bool.true_and]
  have a := m 0 (by decide)
  rw [show d+↑(0:Nat)=d by omega] at a
  exact ⟨⟨u,a,m 1 (by decide),m 2 (by decide)⟩,p⟩

theorem Held.west (h : Held x d w) : Has x (d-9) 9 0x79 := by
  intro i l
  rw [h.front.west _ (by omega),show d-9+↑i-d=(i:Int)-9 by omega]
  exact (show ∀j : Fin 9,(0x79:Nat).testBit j.val=stock (↑j.val-9)
    by decide +kernel) ⟨i,l⟩

theorem Held.toSlot (h : Held x d w) : Slot x d 15 [w] := ⟨w,by simp,h.packet⟩

theorem Held.pass (h : Held x d w) (c : check 9 0x79 6 15 15 3 [w] [v]=true) :
    Held (run x 6) (d-3) v := by
  obtain ⟨z,u,p⟩ := h.toSlot.pass h.west (by decide) c
  have a : z=v := by simpa using u
  rw [a,show d-↑(9:Nat)+↑(6:Nat)=d-3 by omega] at p
  exact ⟨h.front.move,p⟩

private theorem firstTable : ∀q b,check 9 0x79 6 15 15 3 [load q b] [state q b]=true := by
  decide +kernel

private theorem loopTable : ∀q b,check 9 0x79 6 15 15 3 [state q b] [state (!q) b]=true := by
  decide +kernel

theorem launch (h : Start x d q b) : Ready (run x 6) (d-3) q b := h.pass (firstTable q b)

theorem turn (h : Ready x d q b) : Ready (run x 6) (d-3) (!q) b := h.pass (loopTable q b)

theorem cycle12 (h : Ready x d q b) : Ready (run x 12) (d-6) q b := by
  have a := turn (turn h)
  rw [Bool.not_not,←run_add,show d-3-3=d-6 by omega] at a
  exact a

theorem move (h : Ready x d q b) (k : Nat) :
    Ready (run x (12*k)) (d-6*k) q b := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [show 12*(k+1)=12*k+12 by omega,show d-6*↑(k+1)=d-6*↑k-6 by omega,run_add]
    exact cycle12 ih

theorem register (h : Ready x d q b) :
    x (d+9)=q ∧ x (d+13)=(q && b) ∧ x (d+14)=((!q) && b) := by
  have a : x (d+9)=(state q b).testBit 9 := (h.packet 9 (by decide)).symm
  have c : x (d+13)=(state q b).testBit 13 := (h.packet 13 (by decide)).symm
  have e : x (d+14)=(state q b).testBit 14 := (h.packet 14 (by decide)).symm
  rw [a,c,e]
  cases q <;> cases b <;> decide

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
