import Rule30.ForwardLoomToggleStop

/-! One raised bit at the high tag costs exactly one eleven-tick
round. This is the same site as in the permanent suppression test. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)

def delay : Nat → Nat
  | 0 => 0x200000
  | 1 => 0x100000
  | 2 => 0x400000
  | 3 => 0x80000
  | 4 => 0x10000000
  | 5 => 0x40
  | 6 => 0x8000800
  | 7 => 0x1000100
  | 8 => 0x20002000
  | 9 => 0x100010
  | 10 => 0x40404000
  | 11 => 0x40004
  | _ => 0

private theorem table : ∀ j : Fin 11, Valid (124+39*↑j.val) false 5
    (delay j.val) (delay (j.val+1)) := by decide +kernel

variable {x : Row} {n t : Nat} {b : Bool}

theorem pausing (h : Base x (atSite n) 124) (e : word x (atSite n) 5=21) (ht : t≤11) :
    Band (run x t) (atSite n) (124+39*↑t) 5 (delay t) := by
  induction t with
  | zero =>
    refine ⟨h,?_⟩
    change (delay 0).testBit (word x (atSite n) 5)=true
    rw [e]
    decide
  | succ t ih =>
    have v := (ih (by omega)).next (table ⟨t,by omega⟩)
    dsimp only at v
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (124:Int)+39*↑t+39=124+39*↑(t+1:Nat) by omega] at v
    exact v

theorem pause (h : Base x (atSite n) 124) (e : word x (atSite n) 5=21) :
    first x (27+26*n) := by
  have a := pausing h e (by decide : 11≤11)
  have f : Wave (run x 11) (site n) 2 := by
    refine ⟨a.1.phase (by decide +kernel),?_⟩
    have r : ∀ v : Fin 32, (delay 11).testBit v.val=true →
        (flight 2).testBit v.val=true := by decide +kernel
    exact r ⟨word (run x 11) (atSite n) 5,short _ _ 5⟩ a.2
  rw [show 27+26*n=11+(flightTime n-2) by dsimp [flightTime];omega]
  apply first.shift (f.signal (by dsimp [flightTime];omega))
  intro t ht
  exact (pausing h e (by omega : t≤11)).1.quiet (by dsimp [atSite,site];omega)
    (by dsimp [atSite,site];omega)

theorem Packet.delayed (h : Packet x n false) : first (raised x n) (27+26*n) := by
  apply pause h.changed.1
  rw [←Register.clip _ _ (by decide : 5≤10),h.changed.2]
  rcases (show _ ∨ _ from h.read) with f|f <;> rw [f] <;> decide

theorem Packet.control (h : Packet x n b) : rings (raised x n) ↔ b=false := by
  cases b
  · exact iff_of_true h.delayed.rings rfl
  exact iff_of_false h.suppressed (by decide)

end Rule30.ForwardLoom.Toggle
