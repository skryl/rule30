import Rule30.DoubleTapeQuadGateAvoid

/-!
An all-time change in the alarm stream from exactly one physical
toggle in the X bank. Both the program and every later literal
remain in place. There are no extra events during the edit itself.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
open Arithmetic Two.Feedback
open Five.Triple (Stage)
set_option Elab.async false

variable {u : Job} {q : State} {x : Row} {i j k t : Nat}
  {r : Stage} {v w : List Bool} {d : Bool}

theorem approaching (h : (line u (ask 2)).Ready i (run x t) q)
    (le : i≤u.n) (size : t≤9170) : ¬sensor.fires x := by
  have a : Ready 3 u.script (ask 2) (u.n+1) i (run x t) q := h
  have z := (a.launch (Nat.lt_succ_of_le le)).1
  rw [Window,←run_add] at z
  exact Begin.earlier z (show 0<t+3330 by omega) (by omega)

def incident (u : Job) (j k : Nat) (r : Stage) :=
  (line u (ask 2)).challenge (word u (ask 2) 3) j k r

def moment (u : Job) (j k : Nat) (r : Stage) :=
  (line u (ask 2)).instant j k r

theorem single (u : Job) (j k : Nat) (r : Stage) (a : Int) :
    let t := moment u j k r
    incident u j k r t a≠run (word u (ask 2) 3) t a ↔
      a=Alter.site (decide (j=0)) k r := by
  simp only [incident,moment,Arithmetic.Channel.challenge,Nat.lt_irrefl,if_false,
    Nat.sub_self,run]
  exact Arithmetic.Channel.one _ _ _ _ _ _

theorem bounds (u : Job) (j : Nat) (r : Stage) (h : k<8) :
    39140*j+29970≤moment u j k r ∧ moment u j k r<39140*(j+1) := by
  refine ⟨?_,((line u (ask 2)).stop j k r h).1⟩
  exact Nat.le_add_right _ _

theorem after_edit (b : u.y.amount=1) (lt : j<u.x.n) (small : k<8)
    (a : q=0 ∨ q=3)
    (cut : (line u (ask 2)).Ready (j+1) (incident u j k r (39140*(j+1))) q)
    (later : moment u j k r≤t) :
    ¬sensor.fires (incident u j k r t) := by
  have l : j+1≤u.n := by unfold Job.n;omega
  have z := bounds u j r small
  by_cases e : t<39140*(j+1)
  · have h : run (incident u j k r t) (39140*(j+1)-t)=incident u j k r (39140*(j+1)) := by
      rw [incident,Arithmetic.Channel.flow _ _ _ later,Nat.add_sub_of_le (by omega)]
    rw [←h] at cut
    exact approaching cut l (by omega)
  have h : run (incident u j k r (39140*(j+1))) (t-39140*(j+1))=incident u j k r t := by
    rw [incident,Arithmetic.Channel.flow _ _ _ (show moment u j k r≤39140*(j+1) by omega),
      Nat.add_sub_of_le (by omega)]
  have f : Avoid u (j+1) q := by
    refine ⟨?_,fun _ => a⟩
    rcases a with rfl|rfl <;> decide
  rw [←h]
  exact silent_after b _ (by omega) (by omega) f cut

theorem edited (a : u.x.amount=2) (b : u.y.amount=1) (lt : j<u.x.n)
    (e : (u.x.bytes j).bits=v++d::w) (r : Stage) (t : Nat) :
    sensor.fires (incident u j v.length r t) ↔
      ∃ i, 0<i ∧ i≤j ∧ t=date i := by
  have small : v.length<8 := by
    have l := (u.x.bytes j).width
    rw [e,List.length_append,List.length_cons] at l
    omega
  have h := bounds u j r small
  by_cases early : t<moment u j v.length r
  · rw [incident,Arithmetic.Channel.challenge,←moment,if_pos early,pulses a b]
    unfold date Job.n
    constructor <;> rintro ⟨i,g,k,l⟩ <;> exact ⟨i,g,by omega,l⟩
  refine iff_of_false ?_ (by unfold date;rintro ⟨i,g,k,l⟩;omega)
  obtain ⟨q,z,cut,_⟩ := (open_line u (ask 2) 3).altered u.first
    (by unfold Job.n;omega) a lt e r
  rw [Nat.zero_add] at cut
  exact after_edit b lt small z cut (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
