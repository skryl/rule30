import Rule30.TrackCrossedTransfer

/-! At tick 284 the two generated optional bits can be read at
ordinary sites 588 and 1421. The later slot at 1099 and 1311
depends on both. The unedited case takes f=h=true. -/
namespace Rule30.TrackCrossed
open TrackBrake (Holds)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 5000

theorem reset_id (x : Row) : reset x true true=x := by
  funext i
  simp [reset]

theorem feedback {x : Row} {a b : Bool} (g : Holds x 2464 (patch a b)) :
    let y := run x 284
    let z := run x 1152
    (y 528,y 588,y 1361,y 1421)=(a,a,b,b) ∧
    (z 378,z 590,z 1099,z 1311)=
      (!y 528,y 528,y 588 && !y 1361,y 1361 && (y 588 || y 1421)) := by
  have p := joint_read g true true
  dsimp only at p ⊢
  rw [reset_id,←run_add,Bool.and_true,Bool.and_true] at p
  have t := p.1
  simp only [Prod.mk.injEq] at t
  refine ⟨p.1,?_⟩
  rw [t.1,t.2.1,t.2.2.1,t.2.2.2]
  exact p.2

theorem selection (w : Word) (f h : Bool) :
    let x := row w
    let a := atIndex w 2
    let b := atIndex w 6
    let y := reset (run x 284) f h
    let u := run y 868
    (u 378,u 590,u 1099,u 1311)=(!a,a,(a && f) && !b,b && ((a && f) || (b && h))) :=
  (joint_read (base w) f h).2

/-- The earlier extension can change the second X0 without changing
the original input cells or either carrier. -/
theorem first_controls_second (w : Word)
    (a : w[2]?=some true) (b : w[6]?=some false) (f : Bool) :
    let y := run (row w) 284
    let z := reset y f true
    (y 528,y 588,y 1361,y 1421)=(true,true,false,false) ∧
    (∀j,j≠588 → z j=y j) ∧
    pairAt (run z 868)=(false,true,f,false) := by
  have r := joint_read (base w) f true
  have p : atIndex w 2=true := by rw [atIndex,a];rfl
  have q : atIndex w 6=false := by rw [atIndex,b];rfl
  simp only [p,q,Bool.true_and,Bool.false_and,Bool.not_false,Bool.not_true,Bool.and_true] at r
  exact ⟨r.1,fun j l => by simp [reset,l],r.2⟩

/-- With both original letters one, either retained extra copy
suffices for the second X1. All four reset combinations are tested
by the same fixed raw site. -/
theorem either (w : Word) (a : w[2]?=some true) (b : w[6]?=some true) (f h : Bool) :
    let y := run (row w) 284
    run (reset y f h) 868 1311=(f || h) := by
  have r := (joint_read (base w) f h).2
  have p : atIndex w 2=true := by rw [atIndex,a];rfl
  have q : atIndex w 6=true := by rw [atIndex,b];rfl
  simp only [pairAt,p,q,Bool.true_and,Prod.mk.injEq] at r
  exact r.2.2.2

end Rule30.TrackCrossed
