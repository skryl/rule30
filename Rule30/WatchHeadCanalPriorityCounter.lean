import Rule30.WatchHeadCanalPriorityRaw

/-! A counterfactual can reverse the later physical value at the
generated address without changing the alarm, even if there are
tens of thousands of ticks between write and read. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority.Copy

def intervene (n : Nat) (a b : Bool) (t : Nat) :=
  flip (run (board n a b) t) (channel n a b+↑t)

variable (n : Nat) (a b : Bool)

theorem reversed (h : a=true ∨ b=true) (t : Nat) (l : t≤2*total a b) :
    run (intervene n a b t) (2*total a b-t)
      (channel n a b+↑(2*total a b:Nat))=(!(a && b)) := by
  have e : Rightmost (intervene n a b t) (run (board n a b) t) (channel n a b+↑t) := by
    constructor
    · rw [intervene,flip,trial,if_pos rfl]
      cases run (board n a b) t (channel n a b+↑t) <;> decide
    intro i q
    rw [intervene,flip,trial,if_neg (by omega)]
  have f := (e.after (2*total a b-t)).1
  rw [←run_add,show t+(2*total a b-t)=2*total a b by omega,
    show channel n a b+↑t+↑(2*total a b-t:Nat)=channel n a b+↑(2*total a b:Nat)
      by omega,(literal n a b h).2] at f
  exact Bool.eq_not_of_ne f

theorem distinction (h : a=true ∨ b=true) (l : 428≤n) (t : Nat)
    (q : 2*birth a≤t) (r : t≤2*total a b) :
    let i := channel n a b+↑(2*total a b:Nat)
    let y := intervene n a b t
    run y (2*total a b-t) i≠run (board n a b) (2*total a b) i ∧
    Watched.Control.First y (deadline n a-t) ∧
    Watched.Control.First (board n a b) (deadline n a) := by
  refine ⟨?_,?_,(timing n a b l h).2.2.2⟩
  · rw [reversed n a b h t r,(literal n a b h).2]
    cases a <;> cases b <;> decide
  rw [intervene,flip,←focus]
  exact immutable n a b h l t q r _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority.Copy
