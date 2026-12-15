import Rule30.DoubleTapeRhythmCounter

/-! Select an arbitrary moving carry digit. A single fixed reference
orbit for each sign and two-bit operand supplies every tap. Its
period on rays 184 and higher is the signed operation period. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Ruler
open Direction (prepared paired)
open Transit.Front (Rays)
set_option Elab.async false

def reference (p u v : Bool) := Rhythm.mount (prepared p u v) 175

def Generator (p u v : Bool) (r : Nat → Int) := Rays (reference p u v) 129280 r

def atPhase (p u v : Bool) (b : Nat) := frame (reference p u v) (129280*b)

variable {p u v : Bool} {r : Nat → Int}

theorem reference.high (p u v : Bool) (i : Int) (hi : 184≤i) :
    reference p u v i=prepared p u v i :=
  Rhythm.mount.high _ _ _ hi

theorem atPhase.high (p u v : Bool) (b : Nat) (i : Int) (hi : 184≤i) :
    atPhase p u v b i=prepared p u v i := by
  rw [atPhase,Ruler.same (reference.high p u v) _ _ hi,
    prepared.returns _ _ _ _ _ hi]

private theorem fast (p u v : Bool) : Rhythm.Returns (reference p u v) 200 := by
  have high (i : Int) (hi : 201≤i) : reference p u v i=stock 58 i := by
    rw [reference.high _ _ _ _ (by omega),Direction.prepared,
      Ruler.same (paired.install p false (!p) u v).2.2 _ _ hi,DoubleTape.phase]
  intro n i hi
  rw [Ruler.same high _ _ (by omega),high i (by omega),DoubleTape.phase,stock,stock]
  exact Compass.bit.same (by omega)

private theorem repeat_eq {x : Row} {t : Nat} (e : frame x t=x) (n : Nat) :
    frame x (t*n)=x := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ n ih => rw [Nat.mul_succ,add,ih,e]

theorem generator (p u v : Bool) : ∃ r, Generator p u v r := by
  let x := reference p u v
  obtain ⟨s,h,_⟩ := (Rhythm.mount.ready _ 175).rays (fast p u v)
  have tap (k : Nat) : ∃ j, Rightmost (frame x (129280*2^k)) x j := by
    have g := Rhythm.changed h (k+8) 2 0
    rw [Nat.zero_add,Ruler.origin,Rhythm.ticks,Nat.pow_add,
      show 1111*(2^k*2^8)*(2*2+1)=129280*2^k*11 by omega] at g
    have diff : frame x (129280*2^k)≠x := by
      intro eq
      exact g.1 (congrFun (repeat_eq eq 11) _)
    apply exists_rightmost (r:=183) diff
    intro i hi
    exact (atPhase.high p u v (2^k) i (by omega)).trans
      (reference.high p u v i (by omega)).symm
  exact ⟨fun k => Classical.choose (tap k),fun k => Classical.choose_spec (tap k)⟩

theorem Generator.low (g : Generator p u v r) (k : Nat) : r k<184 := by
  apply Int.lt_of_not_ge
  intro hi
  exact (g k).1 ((atPhase.high p u v _ _ hi).trans (reference.high p u v _ hi).symm)

theorem Generator.digit (g : Generator p u v r) (b k : Nat) :
    Rightmost (atPhase p u v (b+2^k)) (atPhase p u v b) (r k) := by
  rw [atPhase,atPhase,Nat.mul_add]
  exact Rays.shift g k _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
