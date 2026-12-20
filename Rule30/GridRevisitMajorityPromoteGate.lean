import Rule30.GridRevisitMajorityPromote

/-!
Repeated Q-pairs leave the 15-ray word in a 24-tick cycle. At the first departure, five cells give the two digits, both sum digits and the overflow. A sixth reports completion.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Promote
open Ripple (history)
variable {q : Bool} {z : Nat}

def readWord (u : Trace) (t w : Nat) := Repeat.manyBits (u.take t).reverse w
def face (a : Bool) := 1683+64*a.toNat
def sum (q b a : Bool) := q ^^ (b && a)
def overflow (q b a : Bool) := q && b && a
def raw (q b a : Bool) := readWord (burst q b) 32 (plate a)

theorem capture {t w l : Nat} {u : Trace}
    (d : Window x n l w.testBit) (e : Future x n u) (r : t≤u.length) :
    Window (steps x t) n l (readWord u t w).testBit := by
  rw [←List.take_append_drop t u,←List.reverse_reverse (u.take t)] at e
  have h := (Live.split e).1
  rw [Fifteen.At,List.length_reverse,List.length_take,Nat.min_eq_left r] at h
  intro i g
  change drop (steps x t) n i=_
  rw [Repeat.before,h,fillLocalMany (x:=drop x n) (y:=w.testBit) d _ _ g,Repeat.many_ok];rfl

theorem restore (h : Distance x n (2*z)) (d : Window x n 15 (plate a).testBit) :
    Window (steps x (24*z)) n 15 (plate a).testBit := by
  induction z with
  | zero => exact d
  | succ z ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨p,q⟩ := h.split
    rw [show 12*(2*z)=24*z by omega] at q
    rw [Nat.mul_succ,steps_add]
    intro i e
    have c : ∀a : Bool, ∀i : Fin 15, (readWord (stack 2).reverse 24 (plate a)).testBit i=
        (plate a).testBit i := by decide +kernel
    exact (capture (ih p) q.future (t:=24) (by decide) i e).trans (c a ⟨i,e⟩)

theorem Arrives.primed (h : Arrives x n z q b a) (l : j≤z) :
    Window (steps x (24*j+8)) n 15 (face a).testBit := by
  obtain ⟨u,t⟩ := Nat.exists_eq_add_of_le l
  have e := h.time
  rw [t,Nat.mul_add] at e
  obtain ⟨r,w⟩ := e.split
  rw [show 12*(2*j)=24*j by omega] at w
  have c : Future (steps x (24*j)) n (digits "20021220") := by
    cases u with
    | zero =>
      rw [Nat.add_zero] at t
      subst z
      have p : burst q b=(digits "02212002").reverse++(burst q b).drop 8 := by
        cases q <;> cases b <;> rfl
      have u := h.future
      rw [p] at u
      exact (Live.split u).1
    | succ m =>
      rw [show 2*(m+1)=1+(2*m+1) by omega] at w
      have u : Future (steps x (24*j)) n ((digits "02212002").reverse++digits "1220") :=
        w.split.1.future
      exact (Live.split u).1
  have f : ∀a : Bool, ∀i : Fin 15, (readWord (digits "20021220") 8 (plate a)).testBit i=
      (face a).testBit i := by decide +kernel
  rw [steps_add]
  intro i g
  exact (capture (restore r h.word) c (t:=8) (by decide) i g).trans (f a ⟨i,g⟩)

theorem Arrives.early (h : Arrives x n z q b a) (l : j<z) :
    steps x (24*j+32) (n+3)=false := by
  rw [show 24*j+32=24*(j+1)+8 by omega,h.primed l 3 (by decide)]
  cases a <;> decide

theorem check (q b a : Bool) :
    let y := (raw q b a).testBit
    y 0=q ∧ y 3=true ∧ y 4=b ∧ y 6=(b ^^ a) ∧ y 10=sum q b a ∧ y 14=overflow q b a := by
  cases q <;> cases b <;> cases a <;> decide +kernel

theorem Arrives.ready (h : Arrives x n z q b a) :
    let y := steps x (24*z+32)
    y (n+0)=q ∧ y (n+3)=true ∧ y (n+4)=b ∧ y (n+6)=(b ^^ a) ∧
    y (n+10)=sum q b a ∧ y (n+14)=overflow q b a := by
  have w : Window (steps x (24*z+32)) n 15 (raw q b a).testBit := by
    rw [steps_add]
    exact capture (restore h.time h.word) h.future (by cases q <;> cases b <;> decide)
  dsimp only
  rw [w 0 (by decide),w 3 (by decide),w 4 (by decide),w 6 (by decide),
    w 10 (by decide),w 14 (by decide)]
  exact check _ _ _

end Promote
end Signed

end Rule30.Grid.Revisit.Majority
