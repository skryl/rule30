import Rule30.WatchHeadCanalForkClock

/-! Both commands of the first pass are genuine. The 10 run
continues through two generated heads. The empty 00 tape never
visits the marked phase with a 1. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Dock.Seed (prog goal source Command legal)
open Ruler (frame)

def rest (a : Bool) := if a then [true] else []
def second (b : Bool) := if b then 8 else 24

variable (n : Nat) (a b : Bool)

theorem age : (sender n a b).E=launch 0 [a,b] := rfl

theorem firstPass :
    let x := sender n a b
    Command x 0 0 (first a) a [b] ∧
    Command x 1 (first a) (second b) b (rest a) := by
  have h := loaded n a b
  refine ⟨legal h ?_ ?_,legal h ?_ ?_⟩
  all_goals try rw [age]
  all_goals cases a <;> cases b <;> decide +kernel

theorem firstState :
    let x := sender n a b
    x.State (CTS.next (source [a,b])) (first a) ∧
    (x.Mark 2 1 (x.row (first a)) ↔ b=true) ∧
    (CTS.next (source [a,b])).tape=b::rest a ∧
    Age.Run prog x 0 2 (first a+second b) := by
  intro x
  obtain ⟨q,r⟩ := firstPass n a b
  have h : x.Loaded prog := loaded n a b
  have e : Age.Run prog x 0 1 (first a) := by
    refine .step (.inr ⟨h,q.2.1⟩) ?_
    rw [Nat.zero_add];exact .ready _
  have u := e.endState (x.start (p:=prog) (w:=[a,b]) rfl)
  have p : goal.marked (CTS.next (source [a,b])) ↔ b=true := by
    cases a <;> cases b <;> unfold Plan.Target.marked <;> decide +kernel
  exact ⟨u,(x.mark (p:=goal) u).symm.trans p,by cases a <;> rfl,
    by
      refine .step (.inr ⟨h,q.2.1⟩) ?_
      rw [Nat.zero_add]
      exact .step (.inr ⟨h,r.2.1⟩) (.ready _)⟩

theorem further :
    let x := sender n true false
    Command x 2 409 3136 true [] ∧ Command x 3 3545 512 true [] := by
  have h := loaded n true false
  refine ⟨legal h ?_ ?_,legal h ?_ ?_⟩
  all_goals try rw [age]
  all_goals decide +kernel

theorem path :
    let x := sender n true false
    Age.Run prog x 0 3 3545 ∧ Age.Run prog x 0 4 4057 := by
  have h := loaded n true false
  obtain ⟨x,y⟩ := firstPass n true false
  obtain ⟨z,w⟩ := further n
  exact ⟨.step (.inr ⟨h,x.2.1⟩) (.step (.inr ⟨h,y.2.1⟩)
      (.step (.inr ⟨h,z.2.1⟩) (.ready _))),
    .step (.inr ⟨h,x.2.1⟩) (.step (.inr ⟨h,y.2.1⟩)
      (.step (.inr ⟨h,z.2.1⟩) (.step (.inr ⟨h,w.2.1⟩) (.ready _))))⟩

theorem generated :
    let x := sender n true false
    let s := source [true,false]
    x.State (iterateSource CTS.next s 3) 3545 ∧
    x.Mark 2 1 (x.row 3545) ∧
    x.State (iterateSource CTS.next s 4) 4057 ∧
    (∀ i<3, ¬goal.marked (iterateSource CTS.next s i)) ∧
    CTS.halted (iterateSource CTS.next s 4) := by
  intro x s
  have a := x.start (p:=prog) (w:=[true,false]) rfl
  have h := (path n).1.endState a
  have g := Dock.Seed.generation.2.2.2.2.2
  exact ⟨h,(x.mark (p:=goal) h).mp g.1,(path n).2.endState a,g.2⟩

theorem deletes :
    let x := sender n false false
    let s := source [false,false]
    x.State (iterateSource CTS.next s 2) 27 ∧ CTS.halted (iterateSource CTS.next s 2) :=
  ⟨(firstState n false false).2.2.2.endState
    ((sender n false false).start (p:=prog) (w:=[false,false]) rfl),rfl⟩

theorem sourceTest : Dock.Seed.marked [a,b] ↔ a=true ∨ b=true := by
  cases b
  · have l := Lane.target a
    cases a <;> simpa using l
  exact iff_of_true ⟨1,by cases a <;> unfold Plan.Target.marked <;> decide +kernel⟩ (.inr rfl)

theorem compared :
    let x := sender n true false
    x.parse (x.row 385) 3 [false,true]=true ∧
    x.parse (x.row 257) 3 [false,false]=true ∧
    x.parse (x.row 409) 6 [true]=true ∧
    x.parse (x.row 281) 6 [false]=true ∧
    (∀ i, Rightmost (frame (x.row 385) i) (frame (x.row 257) i) (x.tap 7)) := by
  intro x
  have v : x.E+257=launch 3 [false,false] := by rw [show x.E=39 from rfl];decide +kernel
  have u : x.E+281=launch 6 [false] := by rw [show x.E=39 from rfl];decide +kernel
  exact ⟨(firstPass n true false).2.1,(x.parsed v ..).mpr ⟨rfl,rfl⟩,
    (further n).1.1,(x.parsed u ..).mpr ⟨rfl,rfl⟩,fun _ => Ruler.front (x.front 257 7) _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
