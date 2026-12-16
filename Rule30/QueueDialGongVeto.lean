import Rule30.QueueDialGongPhysical

/-! A one-cell intervention before a deletion without appends retains the whole first-return test, yet reverses the next live bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

local notation "unitClock" => Portico.unit
variable (q : Clock) (j : Nat) (x : Row)

def veto := Flare.Copy.flip x (q.tap (j+4))

theorem pair (t : Nat) :
    Rightmost (frame (veto q j x) t) (frame x t) (q.tap (j+4)) := by
  apply Ruler.front _ t
  refine ⟨by simp [veto,Flare.Copy.flip],?_⟩
  intro i l
  rw [veto,Flare.Copy.flip,if_neg (by omega)]

theorem same (t : Nat) :
    q.matchesAt (frame (veto q j x) t) q.x (j+4)=q.matchesAt (frame x t) q.x (j+4) := by
  apply Bool.eq_iff_iff.mpr
  rw [q.band,q.band]
  exact forall_congr' fun i => forall_congr' fun l => by rw [(pair q j x t).2 i l]

theorem untouched :
    exposes q j (veto q j x)=exposes q j x := by
  have g := q.decreasing (show j+1<j+4 by omega)
  rw [exposes,exposes,veto,Flare.Copy.flip,if_neg (by omega)]

theorem reversed (t : Nat) :
    exposes q (j+3) (frame (veto q j x) t)=(!exposes q (j+3) (frame x t)) := by
  rw [exposes,exposes,Bool.eq_not_of_ne (pair q j x t).1]
  exact (show ∀a b : Bool, ((!a) == b)=(!(a == b)) by decide) _ _

theorem quiet (p : CTS.Program) (n l t k : Nat) (h : production p (3*n) (exposes q j x)=[]) :
    action p q n j l (veto q j x) t k ↔ action p q n j l x t k := by
  simp only [action,untouched,h,push,first,same]

theorem intervention (p : CTS.Program) (n : Nat) (z : q.P=1) (b c : Bool) (w : Word)
    (h : production p (3*n) b=[]) (t k : Nat) :
    let a := release j (b::c::w)
    let y := veto q j (q.row a)
    action p q n j (b::c::w).length y t k ↔
      a+t=release (j+3) (c::w) ∧ k=(c::w).length ∧ exposes q (j+3) (frame y t)=(!c) := by
  dsimp only
  rw [quiet q j _ p n _ t k (by rw [head,h]),cycle q z,h,List.append_nil,reversed,relative q z]
  constructor
  · rintro ⟨e,s⟩
    exact ⟨e,s,by rw [e,head]⟩
  exact fun g => ⟨g.1,g.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
