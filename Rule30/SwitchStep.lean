import Rule30.SwitchInverse

/-!
A fixed schedule of writes, with no active observer. At tick 11 the
three-bit bank is live. One tick later the low result has been
rewritten on its original ray. The selector reads into the preexisting
bit e. That raw result is exactly the input of the following record.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)
open Packet

structure Ready (r : Row) (i : Int) (x : Bool) (q : Row) : Prop where
  value : r i=x
  tape : Same r i q 0

structure Mid (r : Row) (i : Int) (a b z e : Bool) (q : Row) : Prop where
  data : Has r (i-18) 3 (triple a b z)
  tape : Same r (i-18) (build q 6 5 (reader e)) 0

structure Effect (r : Row) (i : Int) (p : Card) (x : Bool) : Prop where
  input : r i=x
  oldLow : r (i-18)=p.d
  oldHigh : r (i-17)=p.c
  low : right r 11 (i-18)=bank p x
  high : right r 11 (i-17)=select p x
  sideBit : right r 11 (i-16)=side p x
  oldResult : right r 11 (i-24)=p.e
  rewrite : right r 12 (i-18)=(bank p x ^^ (select p x || side p x))
  next : right r 16 (i-24)=act p x

variable {r q : Row} {i : Int} {p : Card} {x a b z e : Bool}

theorem Ready.load (h : Ready r i x (stitch p q)) :
    Has r (i-18) 18 (writer p) :=
  h.tape.copy (built _ _ _ _)

theorem Ready.start (h : Ready r i x (stitch p q)) :
    Mid (right r 11) i (bank p x) (select p x) (side p x) p.e q := by
  have k := h.load
  rw [writer] at k
  exact ⟨write k (x:=x) (by rw [Int.sub_add_cancel,h.value]),
    transmit h.tape (by decide) (writer_sealed p)⟩

theorem Mid.bits (h : Mid r i a b z e q) :
    r (i-18)=a ∧ r (i-17)=b ∧ r (i-16)=z := by
  obtain ⟨u,v,w⟩ := triple_bits a b z
  rw [h.data 0 (by decide)] at u
  rw [h.data 1 (by decide)] at v
  rw [h.data 2 (by decide)] at w
  exact ⟨by simpa using u,by rwa [show i-18+↑(1:Nat)=i-17 by omega] at v,
    by rwa [show i-18+↑(2:Nat)=i-16 by omega] at w⟩

theorem Mid.low (h : Mid r i a b z e q) :
    right r 1 (i-18) = (a ^^ (b || z)) := by
  rw [Ground.step]
  simp only [right,run,Int.natCast_zero,Int.add_zero]
  rw [show i-18+1=i-17 by omega,show i-18+2=i-16 by omega,
      h.bits.1,h.bits.2.1,h.bits.2.2]
  rfl

theorem Mid.load (h : Mid r i a b z e q) : Has r (i-24) 6 (reader e) := by
  have k := h.tape.copy (built _ _ _ _)
  rwa [show i-18-↑(6:Nat)=i-24 by omega] at k

theorem Mid.old (h : Mid r i a b z e q) : r (i-24)=e := by
  have w : (reader e).testBit 0=e := by cases e <;> decide
  rw [h.load 0 (by decide)] at w
  simpa using w

theorem Mid.finish (h : Mid r i a b z e q) :
    Ready (right r 5) (i-24) (e ^^ mux a b z) q := by
  refine ⟨read h.load (by rw [show i-24+6=i-18 by omega];exact h.data),?_⟩
  have k := transmit h.tape (by decide) (reader_sealed e)
  rwa [show i-18-↑(6:Nat)=i-24 by omega] at k

theorem Ready.advance (h : Ready r i x (stitch p q)) :
    Ready (right r 16) (i-24) (act p x) q := by
  have k := h.start.finish
  rw [← Ground.add] at k
  exact k

theorem Ready.effect (h : Ready r i x (stitch p q)) : Effect r i p x := by
  obtain ⟨d,c⟩ := low_bits p
  rw [h.load 0 (by decide)] at d
  rw [h.load 1 (by decide),show i-18+↑(1:Nat)=i-17 by omega] at c
  have k := h.start.low
  rw [← Ground.add] at k
  obtain ⟨u,v,w⟩ := h.start.bits
  exact ⟨h.value,by simpa using d,c,u,v,w,h.start.old,k,h.advance.value⟩

end Rule30.Switch
