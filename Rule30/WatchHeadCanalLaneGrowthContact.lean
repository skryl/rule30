import Rule30.WatchHeadCanalLaneGrowthUnique

/-! Both input letters are actual command taps at the times they
are consumed. When the first is a 1, the second is read together
with the first generated letter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
open Fast (Clock)

variable (n : Nat)

theorem firstMove (a b : Bool) :
    let c := sender n a b
    count a b 1=stage a ∧
    c.RawMove (Fast.shape program) c.x (stage a) ∧
    c.parse (c.row (stage a)) 3 (if a then [b,true] else [b])=true ∧
    c.x (c.tap 1)=a ∧ c.row (stage a) (c.tap 4)=b := by
  intro c
  have e : duration a b 0=stage a := by cases a <;> cases b <;> decide +kernel
  have q : count a b 1=stage a := by rw [count,count,Nat.zero_add,e]
  have f : ¬CTS.halted (current a b 1) := by
    cases a <;> cases b <;> unfold CTS.halted <;> decide +kernel
  have g := (launchAt a b n 0 (by unfold CTS.halted;exact List.cons_ne_nil a [b])).2.2.1
  rw [count,Clock.zero,e] at g
  have h := (launchAt a b n 1 f).2.1
  rw [q,show (current a b 1).tape=(if a then [b,true] else [b]) by
    cases a <;> cases b <;> decide +kernel] at h
  exact ⟨q,g,h,(letters n a b).1,(letters n a b).2.2⟩

theorem times :
    time false false 1=54 ∧ time false false 2=486 ∧
    time false true 1=54 ∧ time false true 2=522700654994118 ∧
    time true false 1=6930 ∧ time true false 2=7362 ∧
    time true false 3=63810 ∧ time true false 4=73026 ∧
    time true true 1=6930 ∧ time true true 2=4181605239958434 := by decide +kernel

theorem afterPass (a : Bool) : 63810<time a true 2 := by cases a <;> decide +kernel

theorem senderRow (a b : Bool) : (sender n a b).x=place n a b := rfl

theorem positiveOrbit : (sender n true false).x=(live 0 n).x := by
  rw [senderRow]
  rw [positive,Lane.initial]

theorem positiveRow (k : Nat) : (sender n true false).row k=(live 0 n).row k := by
  rw [Clock.row,Clock.row,positiveOrbit]
  rfl

theorem positiveTap (i : Nat) : (sender n true false).tap i=(live 0 n).tap i := by
  have h := (sender n true false).change i
  rw [positiveRow,positiveOrbit] at h
  exact h.unique ((live 0 n).change i)

theorem births :
    let c := sender n true false
    c.tap 7=root 0 n+7 ∧ c.tap 10=root 0 n ∧
    c.row 385 (c.tap 7)=true ∧ c.row 409 (c.tap 7)=true ∧
    c.row 3545 (c.tap 10)=true ∧
    c.tap 10+63810=station 0 n+13 := by
  intro c
  unfold c
  rw [positiveTap,positiveTap,positiveRow,positiveRow,positiveRow]
  have h : (live 0 n).row 385 ((live 0 n).tap 7)=true := (Lane.receipt 0 n).2.2.1
  refine ⟨(pins 0 n).2.2.1,(pins 0 n).2.2.2,h,(data 0 n).2.2.1,(data 0 n).2.2.2,?_⟩
  rw [(pins 0 n).2.2.2,root,show T 0=63810 from rfl]
  omega

theorem writes :
    let c := sender n true false
    c.RawMove (Fast.shape program) (c.row 385) 24 ∧
    c.parse (c.row 409) 6 [true]=true ∧
    c.RawMove (Fast.shape program) (c.row 409) 3136 ∧
    c.parse (c.row 3545) 9 [true]=true ∧
    c.Mark 7 3 (c.row 3545) ∧
    c.RawMove (Fast.shape program) (c.row 3545) 512 ∧
    c.State (current true false 4) 4057 := by
  have a := launchAt true false n 1 (by unfold CTS.halted;decide +kernel)
  have b := launchAt true false n 2 (by unfold CTS.halted;decide +kernel)
  have c := launchAt true false n 3 (by unfold CTS.halted;decide +kernel)
  exact ⟨a.2.2.1,b.2.1,b.2.2.1,c.2.1,
    ((sender n true false).mark (p:=goal) c.1).mp generation.2.2.2.2.1,
    c.2.2.1,c.2.2.2⟩

theorem misses (a : Bool) (m : Nat) :
    let c := sender n a true
    let k := 3+7*m
    let y := c.row (count a true k)
    (current a true k).phase=goal.mark ∧
    (∃ w, (current a true k).tape=false::w ∧ c.parse y (3*k) (false::w)=true) ∧
    ¬c.Mark 7 3 y ∧
    c.RawMove (Fast.shape program) y (duration a true k) := by
  intro c k y
  have h := grows a k
  have e : (current a true k).phase=goal.mark := by
    rw [(indexed _ _ _ h.1).1]
    apply Fin.ext
    change 3*k/3%7=3
    unfold k;omega
  have f := forever a n k
  refine ⟨e,?_,f.2.2,f.2.1⟩
  cases v : (current a true k).tape with
  | nil => exact False.elim (h.1 v)
  | cons d w =>
    cases d
    · have p := (launchAt a true n k h.1).2.1
      rw [v] at p
      exact ⟨w,rfl,p⟩
    exact False.elim (h.2 ⟨e,by rw [v];rfl⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
