import Rule30.CopperGuardStamp

/-! Even after a low, a strip west of the gate still agrees with
Flare for the ten ticks needed to align a visit. -/
namespace Rule30.Copper.GuardStamp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000

variable {x : Row} {a i : Int} {t : Nat}

def margin : Nat → Int
  | 0 | 1 | 2 | 3 => 2
  | 4 | 5 => 1
  | 6 => 0
  | 7 => -1
  | _ => -2

def retreat (t : Nat) := decide (margin (t+1)<margin t)

private theorem edge : ∀t : Fin 10, 0<t.val →
    margin (t.val+1)=margin t.val-back (retreat t.val) ∧
      (retreat t.val=true ∨ bit (2+39*↑t.val+margin t.val-1)=true) := by decide +kernel

theorem cut (h : Gate x a) (g : fire x a) (l : 0<t) (b : t≤10) :
    Base (run x t) (a+margin t) (2+39*↑t+margin t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases z : t=0
    · have u := (Coupler.Wicket.commit h g (q:=41-a) (by omega)).1.1
      rw [z,show margin (0+1)=2 by rfl]
      exact u.phase (by omega)
    have e := edge ⟨t,by omega⟩ (by dsimp;omega)
    dsimp only at e
    have r := (ih (by omega) (by omega)).next (d:=retreat t) (e.2.imp_right Or.inl)
    rw [run,e.1,←Int.add_sub_assoc]
    exact r.phase (by omega)

theorem band (h : Gate x a) (l : 0<t) (b : t≤10) :
    Base (run x t) (a-2) (39*↑t) := by
  intro i r
  by_cases g : fire x a
  · have k : -2≤margin t := by
      have f : ∀j : Fin 11,-2≤margin j.val := by decide +kernel
      exact f ⟨t,by omega⟩
    rw [cut h g l b _ (by omega)]
    exact same (by omega)
  rw [(Coupler.Wicket.hold h g (t:=t) (by omega)).1 _ (by omega)]
  exact same (by omega)

end Rule30.Copper.GuardStamp
