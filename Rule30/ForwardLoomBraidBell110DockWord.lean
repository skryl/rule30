import Rule30.ForwardLoomBraidBell110DockClock

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

open Holly.Home (beat label)

def Matches (s : Nat → Bool) (t : Nat) := ∀j : Fin 13,s (t+j.val)=(350:Nat).testBit j.val
def mark (x : Row) := Matches (fun t => run x t sensor)
def Absent := ∀t : Fin 69936,¬Matches rhythm t.val
def LocalWord (d : Bool) (t : Nat) := beat (label (enter (lap (pick d)))) (314+t)

theorem close : ∀d : Bool,∀v : Fin 13,
    Matches (LocalWord d) v.val ↔ v.val=2 ∧ d=false := by
  unfold Matches
  decide +kernel

variable {x : Row} {d : Bool} {t : Nat}

theorem Raw.hears (h : Raw x d) (u : Nat) (l : u≤52414) :
    run x (1005+u) sensor=beat (label (enter (lap (pick d)))) u := by
  have a := h.flight.launching.free.hears (t:=u) (by unfold Holly.Home.rail;omega)
  rw [Holly.Home.start,Fir.view_run,←run_add,Fir.view,show (-790:Int)+(-60)= -850 by decide,
    see,show 40+(965+u)=1005+u by omega] at a
  exact a

theorem Raw.close (h : Raw x d) (v : Fin 13) :
    mark x (1319+v.val) ↔ v.val=2 ∧ d=false := by
  rw [←Bell110Dock.close]
  apply forall_congr'
  intro j
  change run x (1319+v.val+j.val) sensor=_ ↔ _
  rw [show 1319+v.val+j.val=1005+(314+(v.val+j.val)) by omega,h.hears _ (by omega)]
  rfl

theorem rhythm.mod (t : Nat) : rhythm (t%period)=rhythm t := by
  rw [rhythm,rhythm,Nat.mod_mod]

theorem localAt (x : Row) (t : Nat) :
    mark x t ↔ mark (run x (period*(t/period))) (t%period) := by
  apply forall_congr'
  intro j
  change run x (t+j.val) sensor=_ ↔ run (run x _) _ _=_
  rw [←run_add,←Nat.add_assoc,Nat.div_add_mod]

theorem Raw.detector (h : Raw x d) (a : Absent) (t : Nat) :
    mark x t ↔ t%period=1321 ∧ d=false := by
  have b := h.forever (t/period)
  rw [localAt x t]
  by_cases p : 1319≤t%period ∧ t%period≤1331
  · let i : Fin 13 := ⟨t%period-1319,by omega⟩
    have u := b.close i
    have c : 1319+i.val=t%period := Nat.add_sub_of_le p.1
    have r : i.val=2 ↔ t%period=1321 := by omega
    rw [c,r] at u
    exact u
  constructor
  · intro z
    apply False.elim (a ⟨t%period,Nat.mod_lt _ (by decide)⟩ ?_)
    intro j
    have u := z j
    change run (run x _) (t%period+j.val) sensor=_ at u
    rw [b.trace,if_neg (by unfold period at *;omega)] at u
    exact u
  intro z
  omega

theorem reduction :
    Absent ↔ ∀d east t,mark (board d east) t ↔ t%period=1321 ∧ d=false := by
  constructor
  · exact fun a d east t => (starts d east).detector a t
  intro g i z
  have bad : mark (board true (fun _ => false)) i.val := by
    intro j
    have h : run (board true (fun _ => false)) (i.val+j.val) sensor=rhythm (i.val+j.val) := by
      apply Decidable.byContradiction
      intro u
      exact Bool.noConfusion (((starts true (fun _ => false)).difference _).mp u).2
    exact h.trans (z j)
  exact Bool.noConfusion ((g _ _ _).mp bad).2

end Rule30.ForwardLoom.Braid.Bell110Dock
