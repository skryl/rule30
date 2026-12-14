import Rule30.Quad.GliderTallyMachine

/-! The same two stored cells are addressed in all 23 possible
late phases of a probe. During a delay the lower cell changes.
At zero the upper cell changes instead. -/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet
open Table (Reach)

structure Ink (x : Row) (k : Int) (a b z : Bool) : Prop where
  upper : x (k+1145)=(a ^^ z)
  lower : x (k+1144)=(b ^^ (!z))
  check : x (k+1143)=(z || !b)

def InkBits (x : Nat) (a b z : Bool) :=
  x.testBit 1145=(a ^^ z) ∧ x.testBit 1144=(b ^^ (!z)) ∧ x.testBit 1143=(z || !b)

instance (x : Nat) (a b z : Bool) : Decidable (InkBits x a b z) := by unfold InkBits;infer_instance

variable {x : Row} {k : Int} {w n t u : Nat} {a b z : Bool}

theorem Ink.fromBits (h : Has x k n w) (e : 1146≤n) (p : InkBits w a b z) : Ink x k a b z :=
  ⟨(h 1145 (by omega)).symm.trans p.1,(h 1144 (by omega)).symm.trans p.2.1,
   (h 1143 (by omega)).symm.trans p.2.2⟩

theorem Ink.next (h : Ink x k a b z) :
    frame x 1 (k+1143)=(a && (b ^^ z)) := by
  simp only [frame,run,step]
  rw [show k+1143+↑(1:Nat)-1=k+1143 by omega,show k+1143+↑(1:Nat)=k+1144 by omega,
    show k+1144+1=k+1145 by omega,h.check,h.lower,h.upper]
  cases z <;> cases a <;> cases b <;> decide

theorem evolve_add (w i t : Nat) : evolve w (i+t)=evolve (evolve w i) t := by
  induction i generalizing w with
  | zero => rw [Nat.zero_add,evolve]
  | succ i ih => rw [Nat.succ_add,evolve,ih]; rfl

private theorem fromCut (h : Has (frame x t) k n (evolve w t)) (e : t≤u)
    (f : 1146+2*(u-t)≤n) : Has (frame x u) k 1146 (evolve w u) := by
  have z := after h (u-t) f
  rwa [←add,←evolve_add,Nat.add_sub_of_le e] at z

def Input (x : Row) (k : Int) (a b : Bool) :=
  Has x k (entry (.probe a b) false).len (entry (.probe a b) false).raw

theorem Input.ofPair (h : Stored x k (.probe a b) false) (g : Mark x (k+2524) false) :
    Input x k a b := Has.append h g

theorem Input.first (h : Input x k a b) :
    Has (frame x 112) k 2410 (merge a b).raw := (startPath a b h).2

theorem Input.high (h : Input x k a b) :
    Has (frame x 650) k (earlyLength a b) (Tally.high a b).raw := by
  have e := (firstPath a b h.first).2
  change Has (frame (frame x 112) (694-156)) k _ _ at e
  rwa [←add] at e

theorem Input.middle (h : Input x k a b) :
    Has (frame x (midTime a)) k (midLength a b) (Tally.middle a b).raw := by
  have e := (mergePath a b h.first).2
  change Has (frame (frame x 112) (44+midTime a-156)) k _ _ at e
  rw [←add,show 112+(44+midTime a-156)=midTime a by cases a <;> decide] at e
  exact e

theorem Input.before (h : Input x k a b) :
    Has (frame x 1035) k (lastLength a b) (Tally.before a b).raw := by
  have e := (beforePath a b h.middle).2
  change Has (frame (frame x (midTime a)) (1079-(44+midTime a))) k _ _ at e
  rw [←add,show midTime a+(1079-(44+midTime a))=1035 by cases a <;> decide] at e
  exact e

set_option maxRecDepth 12000 in
theorem Input.early (h : Input x k a b) (i : Fin 23) :
    Has (frame x (23+46*i.val)) k 1146 (evolve (entry (.probe a b) false).raw (23+46*i.val)) := by
  let r := 23+46*i.val
  by_cases f : r<112
  · apply fromCut (t:=0) (n:=2562) _ (by omega) (by unfold r at f;omega)
    rw [origin,evolve]
    exact h
  by_cases g : r<650
  · exact fromCut (w:=(entry (.probe a b) false).raw) (t:=112) h.first (by unfold r at f;omega) (by unfold r at g;omega)
  by_cases p : r<midTime a
  · have l : 1709≤earlyLength a b := by cases a <;> cases b <;> decide
    have m : midTime a≤890 := by cases a <;> decide
    exact fromCut (w:=(entry (.probe a b) false).raw) (t:=650) h.high (by unfold r at g;omega) (by unfold r at p;omega)
  by_cases q : r<1035
  · have l : 1146+2*(989-midTime a)≤midLength a b := by cases a <;> cases b <;> decide
    exact fromCut (w:=(entry (.probe a b) false).raw) (t:=midTime a) h.middle (by unfold r at p;omega) (by unfold r at q;omega)
  have l : 1146≤lastLength a b := by cases a <;> cases b <;> decide
  exact fromCut (w:=(entry (.probe a b) false).raw) (t:=1035) h.before (by unfold r at q;omega) (by unfold r at q;omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem dormant (a b : Bool) (i : Fin 23) :
    InkBits (evolve (entry (.probe a b) false).raw (23+46*i.val)) a b false := by
  cases a <;> cases b <;> decide +revert +kernel

theorem Input.idle (h : Input x k a b) (i : Fin 23) :
    Ink (frame x (23+46*i.val)) k a b false :=
  Ink.fromBits (h.early i) (Nat.le_refl _) (dormant ..)

set_option maxRecDepth 20000 in
theorem fromMerge (h : Has x k 2410 (merge a b).raw) :
    Ink (frame x 969) k a b true := by
  apply Ink.fromBits (samplePath a b h).2 (by cases a <;> cases b <;> decide)
  cases a <;> cases b <;> decide +kernel

theorem Input.fire (h : Input x k a b) : Ink (frame x 1081) k a b true := by
  rw [show 1081=112+969 by decide,add]
  exact fromMerge h.first

end Rule30.Quad.Glider.Tally
