import Rule30.TwoReachRaceBorrow

/-!
All sixteen binary truth tables on prior borrow and first-halt
coincidence. Reuse one physical site on every round of a periodic
tape. The timing depends only on shapes, horizon and operand widths.
-/
namespace Rule30.Two.Reach.Race.Decision
open Recurrent (frame)

def duration (d e : Shape) (h k l n m : Nat) :=
  let u := rounds d e h
  let v := (8*(k+l)+120*(m+1)+6*u-(1045+12928*n)+12927)/12928
  13072+142208*(n+v)+700*(m+1)+7*u+4

variable {d e : Shape} (x : Job d) (y : Job e) (h : Nat) (f : Table)

def build (a b n m : Nat) : Machine := Machine.tuned (compile x y h f) a b n m

theorem period (a b n m : Nat) :
    (build x y h f a b n m).period=
      duration d e h (Feedback.Five.Joint.width a) (Feedback.Five.Joint.width b) n m := by
  let k := Feedback.Five.Joint.width a
  let l := Feedback.Five.Joint.width b
  let u := (compile x y h f).turns
  let v := (8*(k+l)+120*(m+1)+6*u-(1045+12928*n)+12927)/12928
  change 13072+142208*(n+v)+700*(m+1)+7*u+4=_
  unfold v u
  rw [turns]
  rfl

variable {w : Machine} {v : Row} {c : Bool}

theorem control (r : w.r=compile x y h f) (g : w.Round v c) :
    frame v (8+slots d e h) 2=(!v 0) ∧ frame v (8+slots d e h) 5=tied x y h ∧
      w.request v c=(f (v 0) (tied x y h) ^^ c) ∧
      w.borrow v c=((f (v 0) (tied x y h) ^^ c) && decide (w.d.a.a=0)) ∧
      w.finish v c 0=((f (v 0) (tied x y h) ^^ c) && decide (w.d.a.a=0) && decide (w.d.b.a=0)) := by
  have t := g.seen
  rw [r] at t
  obtain ⟨j,k,_⟩ := raw _ _ _ _ t
  rw [g.result,g.choice,g.select,r,issue]
  exact ⟨j,k,rfl,rfl,rfl⟩

theorem recurrent (a b n m : Nat) (q : Bool) (i : Nat) :
    let u := build x y h f a b n m
    let v := run (u.input q) (u.period*i)
    let z := run (u.input q) (u.period*(i+1)) 0
    let b₀ := f (v 0) (tied x y h)
    u.Round v false ∧
    run v (13*rounds d e h) (2-6*(rounds d e h:Int))=b₀ ∧
    u.d.final (u.stage v false)+b₀.toNat=
      u.d.initial+Feedback.Five.Stationary.base u.d.a*Feedback.Five.Stationary.base u.d.b*z.toNat ∧
    u.borrow v false=(b₀ && decide (a=0)) ∧
    z=(b₀ && decide (a=0) && decide (b=0)) := by
  let u := build x y h f a b n m
  let v := run (u.input q) (u.period*i)
  obtain ⟨g,s⟩ := u.forever q i
  have p := g.decrement
  have r : u.r=compile x y h f := rfl
  have t := (control x y h f r g).2.2
  rw [Bool.xor_false,s] at t
  rw [t.1,s] at p
  have j := g.seen
  rw [r] at j
  exact ⟨g,(raw _ _ _ _ j).2.2,p,t.2.1,t.2.2⟩

theorem propagate (g : d.Total h) (n m : Nat) (q : Bool) (i : Nat) :
    let u := build x y h Bool.xor 0 0 n m
    let prev := run (u.input q) (u.period*i) 0
    let next := run (u.input q) (u.period*(i+1)) 0
    next≠prev ↔ EqualTime x y := by
  have s := (recurrent x y h Bool.xor 0 0 n m q i).2.2.2.2
  dsimp only
  rw [s,← end_tie x y g]
  cases tied x y h <;> simp

theorem first_five (g : d.m+1≤5) (n m : Nat) (q : Bool) (i : Nat) :
    let u := build x y d.limit Bool.xor 0 0 n m
    run (u.input q) (u.period*(i+1)) 0≠run (u.input q) (u.period*i) 0 ↔ EqualTime x y :=
  propagate x y d.limit (Shape.complete_to_five g) n m q i

end Rule30.Two.Reach.Race.Decision
