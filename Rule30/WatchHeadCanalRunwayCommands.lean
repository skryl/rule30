import Rule30.WatchHeadCanalRunwayClock

/-! Exact row ages and raw move durations. On both 10 and 11
the first two commands leave a 1. It is consumed at phase zero,
generating a further 1 at phase one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Dock.Seed (prog goal source Command legal)
open Fork (second rest)
open Compass.Pulse (Word)

variable (n : Nat) (w : Word)

theorem reports (i : Nat) :
    goal.marked (iterateSource CTS.next (source w) i) ↔
    (sender n w).RawReport (Fast.shape prog) 1 i 0 :=
  (sender n w).rawMarkedStep (p:=goal) (loaded n w)
    ((sender n w).start (p:=prog) (w:=w) rfl) i

theorem single :
    let x := sender n [true]
    Command x 0 0 49 true [] ∧ Command x 1 49 8 true [] ∧
    Age.Run prog x 0 1 49 ∧ x.Mark 2 1 (x.row 49) := by
  have h := loaded n [true]
  have p : Command (sender n [true]) 0 0 49 true [] :=
    legal h (by rw [age];decide +kernel) (by decide +kernel)
  have q : Age.Run prog (sender n [true]) 0 1 49 := .step (.inr ⟨h,p.2.1⟩) (.ready _)
  have u := q.endState ((sender n [true]).start (p:=prog) (w:=[true]) rfl)
  exact ⟨p,legal h (by rw [age];decide +kernel) (by decide +kernel),q,
    ((sender n [true]).mark (p:=goal) u).mp ⟨rfl,rfl⟩⟩

variable (a b : Bool)

theorem firstPass :
    let x := sender n [a,b]
    Command x 0 0 (Fork.first a) a [b] ∧
    Command x 1 (Fork.first a) (second b) b (rest a) := by
  have h := loaded n [a,b]
  refine ⟨legal h ?_ ?_,legal h ?_ ?_⟩
  all_goals try rw [age]
  all_goals cases a <;> cases b <;> decide +kernel

theorem firstState :
    let x := sender n [a,b]
    Age.Run prog x 0 1 (Fork.first a) ∧
    (x.Mark 2 1 (x.row (Fork.first a)) ↔ b=true) ∧
    (CTS.next (source [a,b])).tape=b::rest a ∧
    Age.Run prog x 0 2 (Fork.first a+second b) := by
  intro x
  obtain ⟨q,r⟩ := firstPass n a b
  have h : x.Loaded prog := loaded n [a,b]
  have e : Age.Run prog x 0 1 (Fork.first a) := by
    refine .step (.inr ⟨h,q.2.1⟩) ?_
    rw [Nat.zero_add];exact .ready _
  have u := e.endState (x.start (p:=prog) (w:=[a,b]) rfl)
  have p : goal.marked (CTS.next (source [a,b])) ↔ b=true := by
    cases a <;> cases b <;> unfold Plan.Target.marked <;> decide +kernel
  exact ⟨e,(x.mark (p:=goal) u).symm.trans p,by cases a <;> rfl,
    by
      refine .step (.inr ⟨h,q.2.1⟩) ?_
      rw [Nat.zero_add]
      exact .step (.inr ⟨h,r.2.1⟩) (.ready _)⟩

theorem further :
    let x := sender n [true,b]
    Command x 2 (385+second b) 3136 true [] ∧ Command x 3 (finalStep b) 512 true [] := by
  have h := loaded n [true,b]
  refine ⟨legal h ?_ ?_,legal h ?_ ?_⟩
  all_goals try rw [age]
  all_goals cases b <;> decide +kernel

theorem route :
    let x := sender n [true,b]
    Age.Run prog x 0 3 (finalStep b) ∧ Age.Run prog x 0 4 (finalStep b+512) := by
  have g := loaded n [true,b]
  obtain ⟨u,v⟩ := firstPass n true b
  obtain ⟨y,z⟩ := further n b
  have f : 0+Fork.first true+second b+3136=finalStep b := by cases b <;> decide
  constructor
  · refine .step (.inr ⟨g,u.2.1⟩) (.step (.inr ⟨g,v.2.1⟩) (.step (.inr ⟨g,y.2.1⟩) ?_))
    rw [f];exact .ready _
  refine .step (.inr ⟨g,u.2.1⟩) (.step (.inr ⟨g,v.2.1⟩) (.step (.inr ⟨g,y.2.1⟩) ?_))
  rw [f]
  exact .step (.inr ⟨g,z.2.1⟩) (.ready _)

theorem generated :
    let x := sender n [true,b]
    let s := source [true,b]
    (iterateSource CTS.next s 2).tape=[true] ∧
    (iterateSource CTS.next s 3).tape=[true] ∧
    x.State (iterateSource CTS.next s 3) (finalStep b) ∧
    x.Mark 2 1 (x.row (finalStep b)) ∧
    x.State (iterateSource CTS.next s 4) (finalStep b+512) ∧
    CTS.halted (iterateSource CTS.next s 4) := by
  intro x s
  have a := x.start (p:=prog) (w:=[true,b]) rfl
  have h := (route n b).1.endState a
  exact ⟨by unfold s;cases b <;> decide +kernel,by unfold s;cases b <;> decide +kernel,h,
    (x.mark (p:=goal) h).mp (by cases b <;> exact ⟨rfl,rfl⟩),
    (route n b).2.endState a,by unfold s CTS.halted;cases b <;> decide +kernel⟩

theorem absent (h : true∉w) : ¬Dock.Seed.marked w := by
  have f (s : CTS.Config prog) (i : Nat) (p : true∉s.tape) :
      ¬goal.marked (iterateSource CTS.next s i) := by
    induction i generalizing s with
    | zero => exact fun g => p (List.mem_of_mem_head? g.2)
    | succ i ih =>
      apply ih
      rw [CTS.next]
      split
      · exact p
      rename_i b v h
      simp [h] at p
      cases b <;> simp_all
  rintro ⟨i,g⟩
  exact f (source w) i h g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
