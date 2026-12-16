import Rule30.TagRelayApexTag
import Rule30.TagRelayApexPeriod
import Rule30.TagRelayApexBeaconStream

/-! An unbounded run on common periodic exteriors. The single-column
beacon identifies all empty visits, with no false positives between them. -/
namespace Rule30.TagRelay.Apex.Tag
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Ivy.Fifo (Word line)
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def choose (w : Word) : Nibble := ((List.finRange 16).find? (fun i => tape i == w)).getD 5

theorem choose_tape (i : Nibble) : choose (tape i)=i := by decide +revert +kernel

theorem repeats : Echo.Repeats program 3 := by
  intro n
  unfold program
  rw [Nat.add_comm,same]

theorem encoding : ∃e : Encoding,∀i, Prepared (e.row (tape i)) i := by
  obtain ⟨e,h⟩ := repeats.encoding (by decide) choose
  refine ⟨e,fun i => ?_⟩
  have g := h (tape i)
  rwa [choose_tape] at g

theorem audible : ∀k, Echo.Audible (program k) := fun k => Echo.landing (step k) spins

theorem regular : Beacon.regular false program :=
  fun k => Beacon.finish (step k) (k:=spins) (by decide)

variable {x y : Row} {i j : Nibble}

theorem mark (g : Prepared x i) (n : Nat) :
    run x (visit*n+2115) sensor=decide (reaches i n=[]) := by
  rw [←clock]
  change run x (Echo.sample program n) sensor=_
  rw [Echo.mark audible g n,decide_eq_decide]
  exact empty i n

theorem trace (g : Prepared x i) (h : Prepared y j) (t : Nat) :
    run x t sensor≠run y t sensor ↔
      ∃n,t=visit*n+2115 ∧ (reaches i n=[] ↔ reaches j n≠[]) := by
  rw [Echo.trace audible g h t]
  simp only [Echo.sample,clock,ne_eq,←empty,position]

theorem alarm (g : Prepared x i) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔ ∃n,t=visit*n+2109 ∧ reaches i n=[] := by
  rw [Beacon.stream g regular]
  simp only [clock,←empty,position]

/-- Every initial word uses the same encoding and the same two detector
options for every tick. The read position always returns to the origin. -/
theorem physical : ∃e : Encoding,∀i,
    (∀n,∃j, Holly.Home.Sixteen.Ready (run (e.row (tape i)) (visit*n)) (Stream.tape program n) j ∧
      tape j=line source (tape i) n) ∧
    (∀dense t,Beacon.found false dense (e.row (tape i)) t ↔
      ∃n,t=visit*n+2109 ∧ line source (tape i) n=[]) := by
  obtain ⟨e,h⟩ := encoding
  exact ⟨e,fun i => ⟨execute (h i),alarm (h i)⟩⟩

/-- The first print with each of the four possible older lengths
is repeated on the same trajectory at every lap. -/
def roots : List Nibble := [3,6,4,10]
def age (i : Nibble) := (tape i).length-3

theorem cycle (a : Nibble) (g : a∈roots) (m : Nat) : position a (3*m)=a := by
  have v : ∀u : Nibble, u∈roots → move 2 (move 1 (move 0 u))=u := by decide +kernel
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,next,next,next,ih]
    have p (n : Nat) : move (3*m+n)=move n := by
      unfold move program step
      rw [Nat.mul_add_mod]
    rw [p 2,p 1,show move (3*m)=move 0 from p 0]
    exact v a g

theorem appends (a : Nibble) (g : a∈roots) (m : Nat) :
    reaches a (3*m+2)=true::(tape a).drop 3 ∧
    reaches a (3*m+3)=(tape a).drop 3 ++ bits "011" ∧
    reaches a (3*m+3)=tape a := by
  have v : ∀u : Nibble,u∈roots →
      tape (move 1 (move 0 u))=true::(tape u).drop 3 ∧
      tape u=(tape u).drop 3 ++ bits "011" := by decide +kernel
  have p (n : Nat) : move (3*m+n)=move n := by
    unfold move program step
    rw [Nat.mul_add_mod]
  rw [←(correct a _).2,←(correct a (3*m+3)).2,←Nat.mul_succ,cycle a g,next,next,
    cycle a g,p 1,show move (3*m)=move 0 from p 0]
  exact ⟨(v _ g).1,(v _ g).2,rfl⟩

end Rule30.TagRelay.Apex.Tag
