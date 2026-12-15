import Rule30.CompassBellCrestTempoFieldCarryTapClock

/-! One changed contact has the same logical effect as changing exactly one operand.
From the next return onwards it also gives exactly the same raw clock column. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
open Pulse (Word)
open Recur
open Choral


open Two.Feedback.Five

structure Changes (m v : Menu) (k : Nat) (e f : Bool) : Prop where
  here : Recur.flip (m k) e f=v k
  elsewhere : ∀j,j≠k → m j=v j

variable {m v : Menu} {i j k : Nat} {e f : Bool}

theorem Changes.reverse (h : Changes m v k e f) : Changes v m k e f := by
  refine ⟨?_,fun j l => (h.elsewhere j l).symm⟩
  rw [←h.here]
  cases m k <;> cases e <;> cases f <;> rfl

theorem Changes.before (h : Changes m v k e f) (s : Bool) (l : i≤k) :
    Recur.state m s i=Recur.state v s i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Recur.state,Recur.state,ih (by omega),h.elsewhere i (by omega)]

theorem swapped (a b e f : Bool) :
    Recur.flip (Recur.result a b) e f=Recur.result a (Recur.flip b e f) := by
  cases a <;> cases b <;> cases e <;> cases f <;> rfl

theorem Changes.after (h : Changes m v k e f) (s : Bool) (l : k<i) :
    Recur.flip (Recur.state m s i) e f=Recur.state v s i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Recur.state,Recur.state]
    by_cases p : i=k
    · subst i
      rw [h.before _ (by omega),swapped,h.here]
    rw [←flipResult,ih (by omega),h.elsewhere i p]

theorem Changes.emission (h : Changes m v k e f) (s : Bool) :
    amended (emits m s) k e f=emits v s := by
  funext i
  rw [amended,emits,emits]
  split
  · exact h.before _ (by omega)
  exact h.after _ (by omega)

theorem Changes.response (h : Changes m v k e f) :
    Signals (trace (Choral.initial m false) k e f) (emits v false) := by
  rw [←h.emission]
  exact edited _ _ _ _

theorem Changes.program (h : Changes m v k e f) (l : k<i) :
    Choral.ground m i=Choral.ground v i := by
  have eq (j : Nat) (p : k<j) (n : Nat) :
      Guarded.build (Choral.stream m) j n=Guarded.build (Choral.stream v) j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [Guarded.build,Guarded.build,ih (j+1) (by omega)]
      rw [show Choral.stream m j=Choral.stream v j from
        congrArg Choral.turn (h.elsewhere j (by omega))]
  funext j
  exact congrFun (eq i l _) j

theorem Changes.returned (h : Changes m v k e f) (l : k<i) (s : Bool) :
    let x := trace (Choral.initial m s) k e f (period*i)
    Choral.Loaded v i x ∧ x 0=Recur.state v s i := by
  obtain ⟨u,p⟩ := later (Choral.activated m s).1 e f l
  rw [Choral.Loaded,h.program l] at u
  rw [(Choral.activated _ _).2,h.after _ l] at p
  exact ⟨u,p⟩

theorem Changes.clock (h : Changes m v k e f) (s : Bool) (t : Nat)
    (l : period*(k+1)≤t) :
    trace (Choral.initial m s) k e f t Choral.probe=
      run (Choral.initial v s) t Choral.probe := by
  let i := t/period
  let r := t%period
  obtain ⟨u,p⟩ := h.returned (i:=i) (by unfold i period at *;omega) s
  obtain ⟨w,a⟩ := (Choral.activated v s).1.live i
  rw [(Choral.activated _ _).2] at a
  have g := Choral.compare u.covered w.covered (p.trans a.symm) (t:=r) (by unfold r period;omega)
  rw [show t=period*i+r by unfold r i period;omega,
    same _ _ _ _ (by unfold i period at *;omega),run_add]
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
