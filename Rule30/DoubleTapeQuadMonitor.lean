import Rule30.DoubleTapeQuadSensitive
import Rule30.DoubleTapeQuadReport

/-!
Report any Boolean test of the final return at one stationary
detector. The terminal projection and the closing step both take
3330 ticks. A preceding arithmetic byte always takes 9170 ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic.Job
open Two.Feedback
open Five.Triple (Kind Stage)
open Five.PairLatch (value)
set_option Elab.async false

abbrev Test := State → Bool

def present (f : Test) (q : State) : State := if f q then 0 else 1
def monitor (u : Job) (f : Test) : Stream := fun i =>
  if i<u.n then u.script i else table (present f)
def word (u : Job) (f : Test) (q : State) := Report.word (u.monitor f) (u.n+1) q
def date (u : Job) := 9170*u.n+6660

def channel (u : Job) (f : Test) : Channel (u.monitor f) (u.n+1) where
  delay := 0
  floor := Report.lower (u.monitor f) (u.n+1)
  issue := by
    intro i x q lt d m
    rw [Report.lower_next lt] at d
    exact ⟨d,m⟩

variable {u : Job} {f : Test} {x : Row} {q : State} {i j : Nat}

theorem ready (u : Job) (f : Test) (q : State) :
    (u.channel f).Ready 0 (u.word f q) q := ⟨Report.down _ _ _,Report.here _ _ _⟩

theorem fits (u : Job) (f : Test) : u.Prepared (u.monitor f) (u.n+1) 0 := by
  refine ⟨by omega,?_,?_⟩
  · intro j h
    rw [monitor,if_pos (by unfold Job.n;omega),u.first j h]
  intro j h
  rw [monitor,if_pos (by unfold Job.n;omega),Nat.zero_add,u.second j h]

theorem ceiling (u : Job) (f : Test) : Report.fits (u.monitor f) (u.n+1) := by
  intro i _
  rw [monitor]
  split
  · rw [period];decide
  rw [table_period];decide

theorem when (u : Job) (f : Test) : u.delay (u.channel f)=9170*u.n := by
  rw [u.duration]
  rfl

theorem completed (u : Job) (f : Test) (q : State) :
    u.Trace (u.channel f) (u.word f q) q ∧
    (u.channel f).Ready u.n (run (u.word f q) (9170*u.n)) (u.result q) := by
  have a := execute (u.ready f q) (u.fits f)
  rw [u.when,Nat.zero_add] at a
  exact a

theorem peak (h : (u.channel f).Ready u.n x q) (t : Nat) :
    Report.alarm.fires (run x t) ↔ t=6660 ∧ f q=true := by
  obtain ⟨a,b⟩ := (u.channel f).issue (Nat.lt_succ_self _) h.1 h.2
  rw [monitor,if_neg (by omega)] at a
  obtain ⟨d,r⟩ := Quad.transfer (f:=present f) a b
  change Down (run x 3330) (Report.lower (u.monitor f) (u.n+1) (u.n+1)) at d
  change Mode (run x 3330) (present f q) at r
  by_cases early : t<3330
  · refine iff_of_false ?_ (by omega)
    intro hit
    rw [Report.lower,Nat.sub_self,Report.load] at d
    exact Report.no_open (v:=Report.closing) (t:=3330-t) hit
      (by rw [←run_add,show t+(3330-t)=3330 by omega];exact d) (by omega)
  have e := Report.final d r (t-3330)
  rw [←run_add,show 3330+(t-3330)=t by omega,present] at e
  rw [e]
  cases h : f q <;> simp <;> omega

theorem next (h : (u.channel f).Ready i x q) (lt : i<u.n) :
    (u.channel f).Ready (i+1) (run x 9170) ((u.script i).next q) := by
  obtain ⟨d,m⟩ := (u.channel f).issue (show i<u.n+1 by omega) h.1 h.2
  rw [monitor,if_pos lt] at d
  have z := (Loop.send (p:=u.script i) d m).2
  rw [u.period] at z
  exact z

theorem approach (h : (u.channel f).Ready i (run x j) q) (le : i≤u.n)
    (small : j≤9170) (t : Nat) (lt : t<j) : ¬Report.alarm.fires (run x t) := by
  obtain ⟨d,_⟩ := (u.channel f).issue (show i<u.n+1 from Nat.lt_succ_of_le le) h.1 h.2
  intro a
  exact Report.no_open (v:=u.monitor f i) (t:=j-t) a
    (by rw [←run_add,show t+(j-t)=j by omega];exact d) (by omega)

theorem quiet (h : (u.channel f).Ready i x q) (le : i≤u.n) (t : Nat)
    (lt : t<9170*(u.n-i)) : ¬Report.alarm.fires (run x t) := by
  have go (k : Nat) (r : i+k≤u.n) (a : t<9170*k) : ¬Report.alarm.fires (run x t) := by
    induction k generalizing i x t q with
    | zero => omega
    | succ k ih =>
      have b := next h (by omega)
      by_cases l : t<9170
      · exact approach b (by omega) (by omega) t l
      have z := ih b (by omega) (t:=t-9170) (by omega) (by omega) (by omega)
      rwa [←run_add,show 9170+(t-9170)=t by omega] at z
  exact go (u.n-i) (by omega) lt

theorem exact_time (u : Job) (f : Test) (q : State) (t : Nat) :
    Report.alarm.fires (run (u.word f q) t) ↔ t=u.date ∧ f (u.result q)=true := by
  by_cases low : t<9170*u.n
  · exact iff_of_false (quiet (u.ready f q) (by omega) _ (by omega))
      (by unfold date;omega)
  have e := peak (u.completed f q).2 (t-9170*u.n)
  rw [←run_add,show 9170*u.n+(t-9170*u.n)=t by omega] at e
  exact e.trans (and_congr (by unfold date;omega) Iff.rfl)

def accept : Test := fun q => decide (q=3)
def shortOne : Test := fun q => decide (q=2)

theorem exact (u : Job) (t : Nat) :
    Report.alarm.fires (run (u.word accept 3) t) ↔ t=u.date ∧ min u.x.amount 3≤u.y.amount := by
  rw [u.exact_time,accept,decide_eq_true_eq,u.enough]

theorem marked (u : Job) (t : Nat) :
    Report.alarm.fires (run (u.word shortOne 3) t) ↔
      t=u.date ∧ min u.x.amount 3=u.y.amount+1 := by
  rw [u.exact_time,shortOne,decide_eq_true_eq,Fin.ext_iff,u.asked,request,u.x.initial,
    show (2:State).val=2 by rfl]
  omega

theorem entry_pin (u : Job) (f : Test) (j : Int) : u.word f 0 j≠u.word f 3 j ↔ j= -2 := by
  rw [word,word,Report.word,Report.word]
  split
  · simp;omega
  exact Quad.single _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic.Job
