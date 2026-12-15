import Rule30.WatchHeadCanalWireClock

/-! A fixed raw shape describes both programs. All three active
commands and the physical bit at each launch are specified. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
open Compass.Pulse (Word)
open Fast (Clock)

def Command (q : CTS.Program) (x : Clock) (k n d : Nat) (b : Bool) (v : Word) :=
  let y := x.row n
  let r := 3*k
  x.parse y r (b::v)=true ∧
  x.RawMove (Fast.shape q) y d ∧
  x.rawWait (Fast.shape q) y r b v=d ∧
  x.parse (x.row (n+d)) (r+3) (v++production q r b)=true ∧
  x.E+n=launch r (b::v)

theorem legal {q : CTS.Program} {x : Clock} (g : x.Loaded q) {k n d : Nat} {b : Bool} {v : Word}
    (p : x.E+n=launch (3*k) (b::v)) (f : d=cost q (3*k) b v) :
    Command q x k n d b v := by
  have a : x.E+(n+d)=launch (3*k+3) (v++production q (3*k) b) := by
    rw [←Nat.add_assoc,p,f]
    exact (Queue.crossed q (3*k) b v).2
  exact ⟨(x.parsed p _ _).mpr ⟨rfl,rfl⟩,(x.rawMove g p d).mpr f,
    (x.rawDuration g ..).trans f.symm,(x.parsed a _ _).mpr ⟨rfl,rfl⟩,p⟩

def tail (p a : Bool) : Word := if a then [p] else []
def third (p : Bool) := if p then 64 else 192

variable (n : Nat) (p a b : Bool)

theorem moves :
    let x := sender n p a b
    Command (prog p) x 0 0 (first p a) a [b] ∧
    Command (prog p) x 1 (first p a) (second b) b (tail p a) := by
  have h := loaded n p a b
  refine ⟨legal h ?_ ?_,legal h ?_ ?_⟩
  all_goals try rw [age]
  all_goals cases p <;> cases a <;> cases b <;> decide +kernel

theorem finalMove :
    Command (prog p) (sender n p true b) 2 (last p b) (third p) p [] := by
  refine legal (loaded n p true b) ?_ ?_
  all_goals try rw [age]
  all_goals cases p <;> cases b <;> decide +kernel

theorem arrival :
    let x := sender n p a b
    Age.Run (prog p) x 0 1 (first p a) ∧
    Age.Run (prog p) x 0 2 (first p a+second b) := by
  have h := loaded n p a b
  obtain ⟨u,v⟩ := moves n p a b
  constructor
  · refine .step (.inr ⟨h,u.2.1⟩) ?_
    rw [Nat.zero_add]
    exact .ready _
  refine .step (.inr ⟨h,u.2.1⟩) ?_
  rw [Nat.zero_add]
  exact .step (.inr ⟨h,v.2.1⟩) (.ready _)

theorem finish :
    Age.Run (prog p) (sender n p true b) 0 3 (last p b+third p) := by
  have h := loaded n p true b
  obtain ⟨u,v⟩ := moves n p true b
  have w := finalMove n p b
  refine .step (.inr ⟨h,u.2.1⟩) ?_
  rw [Nat.zero_add]
  exact .step (.inr ⟨h,v.2.1⟩) (.step (.inr ⟨h,w.2.1⟩) (.ready _))

theorem fields :
    let s := source p a b
    (CTS.next s).tape=b::tail p a ∧
    (iterateSource CTS.next s 2).tape=tail p a ∧
    CTS.halted (iterateSource CTS.next s 3) := by
  intro s
  unfold s CTS.halted
  cases p <;> cases a <;> cases b <;> decide +kernel

private theorem emptyNever {s : CTS.Config (prog p)} (h : CTS.halted s) (j : Nat) :
    ¬(goal p).marked (iterateSource CTS.next s j) := by
  induction j generalizing s with
  | zero =>
    intro q
    have l : s.tape.head?=some true := q.2
    rw [show s.tape=[] from h] at l
    contradiction
  | succ j ih =>
    apply ih
    unfold CTS.halted
    rw [CTS.next,show s.tape=[] from h]
    exact h

theorem unique (k : Nat) :
    (goal p).marked (iterateSource CTS.next (source p a b) k) ↔
      k=2 ∧ p=true ∧ a=true := by
  match k with
  | 0 | 1 | 2 =>
    unfold Plan.Target.marked
    cases p <;> cases a <;> cases b <;> decide +kernel
  | k+3 => exact iff_of_false (emptyNever p (fields p a b).2.2 k) (by omega)

theorem answer : marked p a b ↔ p=true ∧ a=true := by
  constructor
  · rintro ⟨k,h⟩
    exact ((unique p a b k).mp h).2
  exact fun h => ⟨2,(unique p a b 2).mpr ⟨rfl,h⟩⟩

theorem reports (k : Nat) :
    (sender n p a b).RawReport [1,0,0] 2 k 0 ↔ k=2 ∧ p=true ∧ a=true :=
  ((sender n p a b).rawMarkedStep (p:=goal p) (loaded n p a b)
    ((sender n p a b).start (p:=prog p) (w:=[a,b]) rfl) k).symm.trans (unique p a b k)

theorem arrivalMark :
    let c := sender n p a b
    c.Mark 3 2 (c.row (first p a+second b)) ↔ p=true ∧ a=true := by
  intro c
  have e := (arrival n p a b).2.endState (c.start (p:=prog p) (w:=[a,b]) rfl)
  exact (c.mark (p:=goal p) e).symm.trans
    ((unique p a b 2).trans (and_iff_right rfl))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
