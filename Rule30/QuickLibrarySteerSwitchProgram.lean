import Rule30.QuickLibrarySteerSwitchPin

namespace Rule30.Quick.Seven.Library.Steer.Switch
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Duet (Send First flight)

/-! Any chain of unit register permutations preserves a fresh
load. Its single control pin stays observable through arbitrarily
many further instructions, any prefix, and the return flight. -/

def flips (w : List Bool) : List Op := w.map (fun b => if b then .toggle else .keep)
def parity : List Bool → Bool
  | [] => false
  | b::w => b ^^ parity w

theorem acts (w : List Bool) (s : Bool) : eval (flips w) s=(s ^^ parity w) := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons b w ih =>
    rw [show flips (b::w)=(if b then Op.toggle else Op.keep)::flips w by rfl,
      eval,ih,parity]
    cases s <;> cases b <;> cases parity w <;> rfl

theorem heard (w : List Bool) (s : Bool) :
    First (install (flips w) s) (s ^^ parity w) (due w.length (s ^^ parity w)) := by
  have q := first (flips w) s
  rw [acts,show (flips w).length=w.length by simp [flips]] at q
  exact q

def program (u : List Op) (b : Bool) (w : List Bool) :=
  u++(Gate.load.op b::flips w)
def contact (u : List Op) (w : List Bool) :=
  home (u.length+(w.length+1))-30*↑u.length

theorem admitted (u : List Op) (w : List Bool) (s b : Bool) :
    Ready (run (install (program u b w) s) (81*u.length))
      (contact u w) (Gate.load.op b::flips w) (eval u s) := by
  have q := (ready (program u b w) s).prefixRun u
  simp only [program,List.length_append,List.length_cons,flips,List.length_map] at q
  exact q

theorem live (u : List Op) (w : List Bool) (s b c : Bool) :
    let x := run (install (program u b w) s) (81*u.length)
    let j := contact u w
    x (j-8)=(!b) ∧
    First (setPin x j .load c) (c ^^ parity w)
      (81*(w.length+1)+flight (c ^^ parity w) (j-30*↑(w.length+1 : Nat))) := by
  have q := admitted u w s b
  constructor
  · rw [show contact u w-8=site .load (contact u w) by simp only [site,Gate.key];omega]
    exact q.pin
  have l : (Gate.load.op c::flips w).length=w.length+1 := by simp [flips]
  have m := (q.change c).report (by rw [l];unfold contact home;omega)
    (by rw [l];unfold contact home;omega)
  rw [l,eval,acts,(pin .load c b (eval u s)).1] at m
  exact m

end Rule30.Quick.Seven.Library.Steer.Switch
