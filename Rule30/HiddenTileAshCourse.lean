import Rule30.HiddenTileAshLoop

/-! The entire first part of a turn shares the low column.
This includes the raw writer and child and also the edited
histories used to test either contact. -/
namespace Rule30.HiddenTile.Ash
open Fir (view)
open Routing.Op (LeftEq)

def edge (p : Bool) (t : Nat) :=
  if t<8635 then run (start p false) t (-8690) else Mast.west ((t-8635)%14) 0

structure Course (p : Bool) (r : Nat → Row) (b : Bool) : Prop where
  initial : Ready p (r 0)
  low : ∀t,∀i,i< -8689 → r (t+1) i=step (r t) i
  common : ∀t,t≤12955 → r t (-8690)=edge p t
  release : East p (view (r 12960) (-8690))
  state : view (r 12960) (-8690) 0=(!b)
  rest : ∀t,r (12960+t)=run (r 12960) t

variable {x : Row} {p b s : Bool} {r v : Nat → Row} {t : Nat}

theorem Ready.early (g : Ready p x) (h : t<8635) : run x t (-8690)=edge p t := by
  rw [edge,if_pos h]
  apply light_cone
  intro i _ u
  exact (g i (by omega)).trans ((initialized p false).1 i (by omega)).symm

theorem Ready.course (g : Ready p x) : Course p (run x) (x 0) := by
  refine ⟨g,fun _ _ _ => rfl,?_,g.east.1,g.east.2,run_add x 12960⟩
  intro t h
  by_cases l : t<8635
  · exact g.early l
  have z := (ready g.loaded).agree (t-8635) (-1) (by omega) (by omega)
  have m := (Cedar.stored (x 0)).1 (t-8635) 0
  rw [arrive,Fir.view_run,←run_add,show 8635+(t-8635)=t by omega,view] at z
  rw [edge,if_neg l]
  exact z.trans m

theorem Course.protected (g : Course p r b) (h : Course p v s) (i : Int)
    (u : i< -8689) (l : i+↑t≤4265) : r t i=v t i := by
  induction t generalizing i with
  | zero => exact (g.initial i (by omega)).trans (h.initial i (by omega)).symm
  | succ t ih =>
    by_cases e : i= -8690
    · rw [e,g.common _ (by omega),h.common _ (by omega)]
    rw [g.low _ _ u,h.low _ _ u,step,step,ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

theorem Course.early (g : Course p r b) (h : Course p v s) (l : t≤12960) :
    r t station=v t station :=
  g.protected h _ (by unfold station;omega) (by unfold station;omega)

theorem Course.atEast (g : Course p r b) (u : Nat) :
    run (view (r 12960) (-8690)) u (-23)=r (12960+u) station := by
  rw [Fir.view_run,view,g.rest]
  rfl

def gap (t : Nat) := t=13004 ∨ t=13006 ∨ t=13008
instance (t : Nat) : Decidable (gap t) := by unfold gap;infer_instance

theorem Course.compare (g : Course p r b) (h : Course p v s) (l : t<period) :
    r t station=if gap t then !b else v t station := by
  by_cases q : t<12960
  · rw [if_neg (by unfold gap;omega),g.early h (by omega)]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  have z := g.release.sample h.release (t:=u) (by unfold period at l;omega)
  rw [g.atEast,h.atEast,g.state] at z
  rw [z]
  split
  · rw [if_pos (by unfold pulse at *;unfold gap;omega)]
  rw [if_neg (by unfold pulse at *;unfold gap;omega)]

theorem Course.advance (g : Course p r b) :
    Ready p (r period) ∧ r period 0=(p && b) := by
  have z := g.release.action
  have e : view (run (view (r 12960) (-8690)) 140044) 8690=r period := by
    funext i
    rw [Fir.view_run,view,view,show (-8690:Int)+(8690+i)=i by omega,←g.rest]
    rfl
  dsimp only at z
  rwa [e,g.state,Bool.not_not] at z

theorem Course.later (g : Course p r b) (u : Nat) : r (period+u)=run (r period) u := by
  rw [show period=12960+140044 from rfl,Nat.add_assoc,g.rest,g.rest,run_add]

end Rule30.HiddenTile.Ash
