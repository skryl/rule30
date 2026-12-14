import Rule30.ForwardMuxCycle

/-!
Assemble the four unequal phases into a common period. After
sixteen writes the accumulator D reverses and every ray below it
returns, including the scratch cell. Thus this register feeds the
unbounded sequence of quarter turns on the same orbit.
-/
namespace Rule30.ForwardMux
open RingScan
open ForwardWall (Through)

structure Packet where
  word : Word
  scratch : Bool
  deriving DecidableEq, Repr

def packet (x : Tape) : Packet := ⟨read x,x 52⟩

def Packet.next (v : Packet) (p : Phase) : Packet :=
  ⟨v.word.next p,v.word.scratch p v.scratch⟩

def Packet.cycle (v : Packet) : Packet :=
  let w := v.word
  let l := w.first.left
  let r := w.first.right
  let z := w.second.left
  let d := w.second.right
  ⟨⟨⟨!l,!r⟩,⟨z ^^ !l,d ^^ (!l && (r == z))⟩⟩,v.scratch ^^ !(l ^^ r ^^ z)⟩

def Packet.reverse (v : Packet) : Packet :=
  ⟨⟨v.word.first,⟨v.word.second.left,!v.word.second.right⟩⟩,v.scratch⟩

def Packet.frame (v : Packet) : Packet :=
  let w := v.word
  let l := w.first.left
  let r := w.first.right
  let z := w.second.left
  let d := w.second.right
  ⟨⟨⟨l,!r⟩,⟨!(z ^^ l ^^ r),d ^^ ((l && r) || z) ^^ v.scratch⟩⟩,v.scratch ^^ z⟩

def Word.mux (w : Word) := if w.first.right then w.second.left else !w.first.left

private theorem arithmetic : ∀ l r z c d : Bool,
    let v := Packet.mk ⟨⟨l,r⟩,⟨z,d⟩⟩ c
    (((v.next .p0).next .p1).next .p2).next .p3=v.cycle ∧
    v.cycle.cycle.cycle.cycle=v.reverse ∧
    v.cycle.frame.word.second.right=(v.frame.word.second.right ^^ v.frame.word.mux) :=
  by decide +kernel

theorem Packet.four (v : Packet) :
    (((v.next .p0).next .p1).next .p2).next .p3=v.cycle :=
  (arithmetic v.word.first.left v.word.first.right v.word.second.left
    v.scratch v.word.second.right).1

theorem Packet.sixteen (v : Packet) : v.cycle.cycle.cycle.cycle=v.reverse :=
  (arithmetic v.word.first.left v.word.first.right v.word.second.left
    v.scratch v.word.second.right).2.1

theorem Packet.mux (v : Packet) :
    v.cycle.frame.word.second.right=(v.frame.word.second.right ^^ v.frame.word.mux) :=
  (arithmetic v.word.first.left v.word.first.right v.word.second.left
    v.scratch v.word.second.right).2.2

variable {p : Phase} {x y : Tape}

theorem Anchor.packet_step (h : Anchor p x) :
    packet (steps x p.duration)=(packet x).next p := by
  rw [packet,h.step.2,h.scratch]
  rfl

theorem Anchor.round (h : Anchor .p0 x) :
    Anchor .p0 (steps x 32768) ∧ packet (steps x 32768)=(packet x).cycle := by
  have a := h.step.1
  have b := a.step.1
  have c := b.step.1
  rw [show 32768=Phase.p0.duration+Phase.p0.next.duration+Phase.p0.next.next.duration+
    Phase.p0.next.next.next.duration by decide,steps_add,steps_add,steps_add]
  refine ⟨c.step.1,?_⟩
  rw [c.packet_step,b.packet_step,a.packet_step,h.packet_step]
  exact (packet x).four

theorem Anchor.turn (h : Anchor .p0 x) :
    Anchor .p0 (steps x 131072) ∧ packet (steps x 131072)=(packet x).reverse := by
  have a := h.round.1
  have b := a.round.1
  have c := b.round.1
  rw [show 131072=32768+32768+32768+32768 by decide,steps_add,steps_add,steps_add]
  refine ⟨c.round.1,?_⟩
  rw [c.round.2,b.round.2,a.round.2,h.round.2,Packet.sixteen]

private theorem endpoint (h : Anchor .p0 x) (a : Anchor .p0 y)
    (e : packet y=(packet x).reverse) : ForwardCarry.Difference y x ⟨52⟩ := by
  refine ⟨?_,congrArg (fun v => v.word.second.right) e⟩
  intro j l
  change j≤52 at l
  change y j=x j
  by_cases t : j≤48
  · exact (a j t).trans (h j t).symm
  rcases (show j=49 ∨ j=50 ∨ j=51 ∨ j=52 by omega) with rfl|rfl|rfl|rfl
  · exact congrArg (fun v => v.word.first.left) e
  · exact congrArg (fun v => v.word.first.right) e
  · exact congrArg (fun v => v.word.second.left) e
  exact congrArg Packet.scratch e

theorem Anchor.point (h : Anchor .p0 x) :
    ForwardQuarter.Point x (ForwardQuarter.period 7) 53 := by
  rw [show ForwardQuarter.period 7=131072 by decide]
  exact ⟨by decide,endpoint h h.turn.1 h.turn.2⟩

end Rule30.ForwardMux
