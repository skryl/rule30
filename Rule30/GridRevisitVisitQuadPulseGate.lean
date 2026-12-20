import Rule30.GridRevisitVisitQuadPulse

/-!
The last marker H and a live phase-2 register jointly determine a three-site contact. The proof uses at most 27 incoming trits. Every possible continuation is allowed after the marker.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse
open PairRegister (Data)
open Three (western)

variable {x : Tape} {y : Row} {n w t : Nat} {a : Trace} {b c d e h : Bool}

def repr (b c d e : Bool) := bits 2 (b.toNat+2*c.toNat+4*d.toNat+8*e.toNat)

def computed (a : Trace) (t w : Nat) :=
  Repeat.manyBits (List.replicate (t-a.length) cold ++ a.reverse) w

theorem extrapolateWidth {d : Nat} (g : ∀r,r<d → drop x n r=w.testBit r) (t : Nat) :
    ∀r,2*t≤r → r<d →
    drop (steps x t) n r=(Repeat.manyBits (List.replicate t cold) w).testBit r := by
  induction t with
  | zero => exact fun _ _ l => g _ l
  | succ t ih =>
    intro r l m
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤r)
    rw [List.replicate_succ,Repeat.manyBits,←Repeat.next_ok,Nat.add_comm 2 r]
    let z := drop (steps x t) n
    change drop (push (steps x t)) n _=_
    rw [drop,←Nat.add_assoc,push,Nat.add_assoc n r 1]
    change (z (r+2) ^^ (z (r+1) || z r))=_
    unfold z
    rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
    rfl

theorem knownWidth {d : Nat} (f : Future x n a) (g : ∀r,r<d → drop x n r=w.testBit r) (l : a.length≤t)
    (r : Nat) (p : 2*(t-a.length)≤r) (q : r<d) :
    steps x t (n+r)=(computed a t w).testBit r := by
  have u : ∀r,r<d → drop (steps x a.length) n r=(Repeat.manyBits a.reverse w).testBit r := by
    intro j hj
    rw [Repeat.before,show trace _ _ _=_ from f,←Repeat.many_ok]
    exact fillLocalMany g _ j hj
  have e := extrapolateWidth u (t-a.length) r p q
  rw [←steps_add,Nat.add_sub_of_le l] at e
  rw [computed,←Repeat.many_ok,fill_append,Repeat.many_ok,Repeat.many_ok]
  exact e

theorem extrapolate (g : Low (drop x n) w) (t : Nat) :
    ∀r,2*t≤r → r<42 →
    drop (steps x t) n r=(Repeat.manyBits (List.replicate t cold) w).testBit r :=
  extrapolateWidth (d:=42) g t

theorem known (f : Future x n a) (g : Low (drop x n) w) (l : a.length≤t)
    (r : Nat) (p : 2*(t-a.length)≤r) (q : r<42) :
    steps x t (n+r)=(computed a t w).testBit r :=
  knownWidth (d:=42) f g l r p q

private theorem table : ∀h b c d e : Bool,
    let q := computed (edge h) 45 (repr b c d e)
    let r := computed (edge h) 46 (repr b c d e)
    q.testBit 37=(!h) ∧ q.testBit 38=(!b) ∧ q.testBit 39=(!c) ∧
    r.testBit 40=(b ^^ d) ∧ r.testBit 41=(e ^^ (if b then d else c)) := by
  decide +kernel

theorem raw (s : State y 2 (b,c) (d,e)) : Low (western y) (repr b c d e) := by
  have z : ∀ b c d e : Bool, ∀ j : Fin 42,
      (repr b c d e).testBit j.val=if j.val<38 then (Three.word 2).testBit j.val
      else if j.val=38 then b else if j.val=39 then c else if j.val=40 then d else e := by
    decide +kernel
  intro j l
  rw [z b c d e ⟨j,l⟩]
  by_cases q : j<38
  · rw [if_pos q];exact s.pair.clock.cells j q
  rcases (by omega : j=38 ∨ j=39 ∨ j=40 ∨ j=41) with rfl|rfl|rfl|rfl
  · exact congrArg Prod.fst s.pair.data
  · exact congrArg Prod.snd s.pair.data
  · exact congrArg Prod.fst s.data
  exact congrArg Prod.snd s.data

structure Contact (x : Tape) (n : Nat) (h b c d e : Bool) : Prop where
  key : x (n+37)=(!h)
  mask : x (n+38)=(!b)
  bit : x (n+39)=(!c)
  guard : push x (n+40)=(b ^^ d)
  gate : push x (n+41)=(e ^^ (if b then d else c))

theorem sense (z : panel x n y) (s : State y 2 (b,c) (d,e)) (f : Future x n (edge h)) :
    Contact (steps x 45) n h b c d e := by
  have g : Low (drop x n) (repr b c d e) := fun j l => (z j l).trans (raw s j l)
  have p : 27≤(edge h).length ∧ (edge h).length≤28 := by cases h <;> decide
  obtain ⟨r,u,v,w,j⟩ := table h b c d e
  exact ⟨(known f g (by omega : (edge h).length≤45) 37 (by omega) (by decide)).trans r,
    (known f g (by omega : (edge h).length≤45) 38 (by omega) (by decide)).trans u,
    (known f g (by omega : (edge h).length≤45) 39 (by omega) (by decide)).trans v,
    (known f g (by omega : (edge h).length≤46) 40 (by omega) (by decide)).trans w,
    (known f g (by omega : (edge h).length≤46) 41 (by omega) (by decide)).trans j⟩

end Quad.Pulse

end Rule30.Grid.Revisit.Visit
