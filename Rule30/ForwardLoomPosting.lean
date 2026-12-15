import Rule30.ForwardLoomOffsetHistory

/-! A final spaced pass supplies a genuine production command.
The first bit of its appended token will become the later U head. -/
namespace Rule30.SparseTag.Posting
open Depth (Walk)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open Lift (raise space)

def prior (d : Nat) (xs : Line) := Lift.command (d+1) (Select.inner xs false) 1
def writes (d : Nat) (xs : Line) := prior d xs+35
def ready (d : Nat) (xs : Line) := writes d xs+1
def out (xs : Line) := stream (space (Books.tail xs))++stream Select.lead
def pending (xs : Line) := [false,false,false,false,false,false]++out xs
def live (xs : Line) := pending xs++Select.U

variable (d : Nat) (xs : Line)

theorem times :
    Select.size (d+1) xs≤prior d xs ∧
    Select.base (d+1) xs=prior d xs+14*(xs.length+4) ∧
    Select.index (d+1) xs=ready d xs+(pending xs).length ∧
    ready d xs<Select.base (d+1) xs := by
  have h : 2^1*((Select.inner xs false).length+2)≤
      2^(d+1)*((Select.inner xs false).length+2) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have a : (pending xs).length=14*(xs.length+1)+20 := by
    rw [pending,out,List.length_append,List.length_append,lineSize,lineSize,
      show space (Books.tail xs)=raise 1 (Books.tail xs) from rfl,Lift.width,
      Books.tail,List.length_append,show Select.lead.length=2 from rfl]
    simp;omega
  rw [a]
  simp only [Select.size,Select.index,Select.base,Lift.joint,ready,writes,prior,
    Lift.command,Lift.size,Select.inner,List.length_cons,show 2^1=2 from rfl] at *
  omega

theorem initial (b : Bool) :
    Walk (CTS.initial program (Select.raw (d+1) xs b)) (prior d xs)
      (atPhase 0 (stream (space (Select.line xs b)))) :=
  Lift.pass (d+1) (Select.inner xs b) false 1 (by omega)

theorem head :
    state program (Select.raw (d+1) xs true) (writes d xs)=atPhase 7 (true::pending xs) := by
  let u := space Select.lead++[some true]
  have h : Pass 0 u 7 Select.lead False := app (Lift.shrinks Select.lead) Depth.first
  let v := some true::space (Books.tail xs)
  have a : space (Select.line xs true)=u++v := rfl
  have g := initial d xs true
  rw [a,stream_append] at g
  have l : (stream u).length=35 := by rw [lineSize];rfl
  have t := g.compose (Walk.sweep h (stream v))
  rw [l] at t
  rw [state,←At,writes,t.1]
  rfl

theorem posted :
    state program (Select.raw (d+1) xs true) (ready d xs)=atPhase 8 (live xs) := by
  rw [ready,Focus.Path.successor,head]
  rfl

theorem smaller (b : Bool) : Couple.Path target (Select.raw (d+1) xs b) (ready d xs+1) :=
  fun i h => Select.path (d+1) xs b i
    (by have := (times d xs).2.2.2;unfold Select.index;omega)

theorem bounds :
    Select.size (d+1) xs≤ready d xs ∧ ready d xs<Select.index (d+1) xs ∧
    ready d xs≤2*Select.size (d+1) xs := by
  have := times d xs
  have := (Select.lower (d+1) xs).2.2.1
  unfold Select.index
  unfold ready writes at *;omega

end Rule30.SparseTag.Posting
