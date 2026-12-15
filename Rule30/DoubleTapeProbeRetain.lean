import Rule30.DoubleTapeProbeDigit

/-! The return from the early two-bit write to the next opening
transports *every* possible replacement value on those very cells.
The geometric input, taken above the digit, continues unaffected. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
open Ruler
set_option Elab.async false

theorem Stored.same {x y : Row} {p : Bool} {n : Nat} (h : Stored x p n)
    (e : ∀ j≥(-2:Int), y j=x j) : Stored y p n := by
  have q : high y=high x := by
    funext j
    rw [high,high]
    split
    · rfl
    exact e _ (by omega)
  exact ⟨fun i hi => (e _ (by omega)).trans (h.1 _ hi),q.symm ▸ h.2⟩

namespace Wheel

def digit (x : Row) : Digit := ⟨value x,by
  unfold value
  have := Bool.toNat_le (x (-7))
  have := Bool.toNat_le (x (-8))
  omega⟩
def set (x : Row) (d : Digit) : Row := fun j =>
  if -8≤j ∧ j< -6 then (word d).testBit (j+8).toNat else x j
def command (x : Row) (b : Bool) : Row := fun j => if j=0 then b else x j

variable {x y : Row} {d : Digit} {n i : Nat}

theorem set.high (x : Row) (d : Digit) (j : Int) (lo : -6≤j) : set x d j=x j :=
  if_neg (by omega)

theorem set.outside (x : Row) (d : Digit) (j : Int) (a : j≠ -8) (b : j≠ -7) :
    set x d j=x j := if_neg (by omega)

theorem set.digit (x : Row) (d : Digit) : Wheel.digit (set x d)=d := by
  apply Fin.ext
  apply read
  intro i hi
  rw [set,if_pos (by omega),show ((-8:Int)+↑i+8).toNat=i by omega]

theorem Ready.same (h : Ready x d n) (e : ∀ j≥(-8:Int), y j=x j) : Ready y d n :=
  ⟨h.1.same (fun _ _ => e _ (by omega)),fun i hi => (e _ (by omega)).trans (h.2 _ hi)⟩

theorem Ready.change (h : Ready x d n) (b : Digit) : Ready (set x b) b n := by
  refine ⟨h.1.same (fun _ _ => set.high x b _ (by omega)),?_⟩
  intro i hi
  by_cases a : i<2
  · rw [set,if_pos (by omega),show ((-8:Int)+↑i+8).toNat=i by omega]
  have r : ∀ u v : Digit, ∀ j : Fin 6, 2≤j.val →
      (word u).testBit j.val=(word v).testBit j.val := by decide +kernel
  rw [set.high _ _ _ (by omega),h.2 i hi,r d b ⟨i,hi⟩ (by dsimp;omega)]

theorem same_two (e : ∀ j≥(-6:Int), y j=x j) (a : value y=value x) :
    ∀ j≥(-8:Int), y j=x j := by
  have eq (s t u v : Bool) : s.toNat+2*t.toNat=u.toNat+2*v.toNat → s=u ∧ t=v :=
    by decide +revert
  obtain ⟨q,r⟩ := eq (y (-7)) (y (-8)) (x (-7)) (x (-8)) a
  intro j lo
  by_cases h : j= -7
  · exact h ▸ q
  by_cases k : j= -8
  · exact k ▸ r
  exact e _ (by omega)

theorem Ready.retain (h : Ready x d (n+1))
    (a : ∀ j≥(-6:Int), y j=frame x 16 j) :
    Ready (frame y 64624) (digit y) n := by
  have e := h.change (digit y+1)
  have k : pred (digit y+1)=digit y :=
    (show ∀ u : Digit, pred (u+1)=u by decide) _
  have eq : ∀ j≥(-8:Int), y j=frame (set x (digit y+1)) 16 j := by
    apply same_two
    · intro j lo
      rw [a j lo,Ruler.same (set.high x (digit y+1)) _ _ lo]
    rw [e.write,decide_eq_false (by omega),turn,if_neg (by decide),k]
    rfl
  have t := e.tick
  rw [k,show 64640=16+64624 by decide,Ruler.add] at t
  exact t.same (Ruler.same eq _)

theorem Ready.inject (h : Ready x d (n+1)) (b : Digit) :
    Ready (frame (set (frame x 16) b) 64624) b n := by
  have a := h.retain (set.high (frame x 16) b)
  rwa [set.digit] at a

theorem Ready.select (h : Ready x d n) (b : Bool) :
    value (frame (command (frame x 11) b) 5)=(turn d b).val := by
  apply Wheel.read
  apply gate
  intro i hi
  by_cases l : i<8
  · rw [command,if_neg (by omega),h.panel _ hi,Wheel.panel,Wheel.panel,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,decide_eq_false (by omega)]
    rfl
  rw [show i=8 by omega,command,if_pos (by decide)]
  exact (show ∀ k : Digit, ∀ s : Bool, s=(Wheel.panel (word k) 6 s).testBit 8
    by decide +kernel) _ _

theorem Ready.visit (h : Ready x d n) (le : i≤n) :
    let y := frame x (duration i)
    let k := sub d i
    Ready y k (n-i) ∧ value y=k.val ∧
    frame y 11 0=decide (i=n) ∧ value (frame y 16)=(turn k (decide (i=n))).val := by
  have t := h.advance le
  have a := t.1.probe.2
  have b := t.write
  simp only [Bool.false_xor,show n-i=0 ↔ i=n by omega] at a b
  exact ⟨t,t.read,a,b⟩

end Wheel
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
