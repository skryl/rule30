import Rule30.BobbinTallyPort

/-! The three layers on an installed Rule 30 row. Each observed
signal is a physical moving-head reading, including both full FIFO
states before and after its sampled append or skip. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false
set_option maxRecDepth 12000


variable (f : Word → Bool) (x : Word) (c : Bool) (a : Word)

def seed := Weft.seed (device f a.length).task x (c::a)

theorem stage (e : f x=false) (n : Nat) :
    phase (date f x a.length n)=4 ∧
    line source (seed f x c a) (date f x a.length n)=layer (program c a) n := by
  have h := turn (initial _ _ _ (show (device f a.length).accept x=false from e) (code f x c a)) n
  rw [←sameDate f x c a]
  exact h

theorem calendar (e : f x=false) (n : Nat) :
    let j := date f x a.length n
    j+(line source (seed f x c a) j).length=date f x a.length (n+1) := by
  dsimp only
  rw [(stage f x c a e n).2,←sameDate f x c a,←sameDate f x c a (n+1)]
  rfl

theorem changeable (e : f x=false) {r : Nat} (l : span a.length≤r) :
    possible (seed f x c a) (date f x a.length (3*r)) r a.length c a := by
  have t := stage f x c a e (3*r)
  exact cause (w:=extra c a) t.1 l t.2

def observed (d : Port) (x y : Word) (j r n m : Nat) :=
  ∀i≤r,Seen d x y (j+readout r n i) 2 (decide (m=i))

theorem physical (e : f x=false) {r : Nat} (l : span a.length≤r) :
    let n := a.length
    let d := device f n
    let y := c::a
    let atTime := date f x n
    reads d x y (atTime (3*r)) (operands r n) a ∧
    reads d x y (atTime (3*r+1)) (pins r n) (answer n (total a) c) ∧
    observed d x y (atTime (3*r+2)) r n (total a+c.toNat) := by
  have q := changeable f x c a e l
  have t := q.2.2.1
  rw [calendar f x c a e] at t
  have y := t.2.2.1
  rw [calendar f x c a e] at y
  have g : (device f a.length).accept x=false := e
  exact ⟨observe g q.2.1,observe g t.2.1,fun _ h => observes _ _ _ g (y _ h)⟩

theorem late (e : f x=false) (n : Nat) :
    let d := device f a.length
    let j := date f x a.length n
    n<Weft.time d.task x (c::a) j ∧
    n<(line source (seed f x c a) j).length ∧
    Weft.seen d.task x (c::a) j (layer (program c a) n) := by
  have g : (device f a.length).accept x=false := e
  have t := grows _ _ _ g (code f x c a) (nonempty _ _) n
  dsimp only at t ⊢
  rw [sameDate] at t
  rw [(stage f x c a e n).2]
  exact ⟨t.1,t.2.1,t.2.2.1⟩


end Rule30.ForwardLoom.Bobbin.Trit.Tally
