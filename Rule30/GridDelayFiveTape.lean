import Rule30.GridDelayFiveFlags

/-!
Keep the five ones and put any tape on rays -30 and below. Two
generated instructions act on four independent tape cells. The first
changes the selector and one of two scratch cells. The second uses
the new values, restores all three and writes OR into the target by
XOR. No initial history is placed on the tape.
-/
namespace Rule30.Grid.DelayWord.Five.Tape
open Ruler (frame)
open HiddenTile (Strip)
open Receiver (evolved)
open Serial (Present)

structure Bits where
  p : Bool
  q : Bool
  z : Bool
  w : Bool
deriving DecidableEq, Repr

def footer (x : Row) := ∀ i≥ -29,x i=seed i
def read (x : Row) : Bits := ⟨x (-30),x (-31),x (-32),x (-33)⟩
def pack (a : Bits) := 8*a.p.toNat+4*a.q.toNat+2*a.z.toNat+a.w.toNat
def insert (a : Bits) (lower : Row) : Row := fun i =>
  if -29≤i then seed i else if -33≤i then (pack a).testBit (i+33).toNat else lower i

def first (a : Bits) : Bits :=
  ⟨!a.p,a.q ^^ !a.p,a.z ^^ a.p,a.w ^^ a.z ^^ !(a.p || a.q)⟩
def second (a : Bits) : Bits :=
  ⟨!a.p,a.q ^^ a.p,a.z ^^ !a.p,a.w ^^ a.z ^^ a.p⟩
def answer (a : Bits) : Bits := {a with w := a.w ^^ (a.p || a.q)}

theorem pack_facts (a : Bits) :
    pack a<16 ∧ (pack a).testBit 3=a.p ∧ (pack a).testBit 2=a.q ∧
      (pack a).testBit 1=a.z ∧ (pack a).testBit 0=a.w := by
  have f : ∀ p q z w,
      let x := pack ⟨p,q,z,w⟩
      x<16 ∧ x.testBit 3=p ∧ x.testBit 2=q ∧ x.testBit 1=z ∧ x.testBit 0=w :=
    by decide
  exact f a.p a.q a.z a.w

theorem inserted (a : Bits) (lower : Row) :
    footer (insert a lower) ∧ read (insert a lower)=a ∧ ∀ i< -33,insert a lower i=lower i := by
  obtain ⟨_,p,q,z,w⟩ := pack_facts a
  constructor
  · intro i l
    rw [insert,if_pos l]
  constructor
  · change Bits.mk ((pack a).testBit 3) ((pack a).testBit 2)
      ((pack a).testBit 1) ((pack a).testBit 0)=a
    rw [p,q,z,w]
  intro i l
  rw [insert,if_neg (by omega),if_neg (by omega)]

theorem cells (x : Row) : Strip x (-33) 4 (pack (read x)) := by
  obtain ⟨_,a,b,c,d⟩ := pack_facts (read x)
  intro i h
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl
  · exact d.symm
  · exact c.symm
  · exact b.symm
  exact a.symm

theorem decoded {x : Row} {a : Bits} (h : Strip x (-33) 4 (pack a)) : read x=a := by
  obtain ⟨_,p,q,z,w⟩ := pack_facts a
  change Bits.mk (x (-33+↑(3:Nat))) (x (-33+↑(2:Nat))) (x (-33+↑(1:Nat)))
    (x (-33+↑(0:Nat)))=a
  rw [h 3 (by decide),h 2 (by decide),h 1 (by decide),h 0 (by decide),p,q,z,w]

theorem installed {x : Row} (h : footer x) : Present x 0 := by
  constructor
  · intro j l
    exact (h _ (by omega)).trans (Serial.start.1 j l)
  intro r u
  exact (h _ (by omega)).trans (start.2 _ u)

theorem act {x : Row} {j : Nat} (h : Present x j) (t : Nat) (a : Bits)
    (e : evolved t (2^4*Serial.word j+pack (read x))%16=pack a) :
    read (frame x t)=a := by
  have g := HiddenTile.Pace.join (j:=-29) (l:=4) (cells x) (Serial.extend h (2*t))
    (pack_facts (read x)).1
  have f := Receiver.cone g t
  have u : 4≤4+2*t-2*t := by omega
  exact decoded (f.trim u e)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem instructions (a : Bits) :
    evolved 512 (2^4*Serial.word 0+pack a)%16=pack (first a) ∧
    evolved 512 (2^4*Serial.word 1+pack a)%16=pack (second a) ∧
    second (first a)=answer a := by
  have g : ∀ p q z w,
      let y : Bits := ⟨p,q,z,w⟩
      evolved 512 (2^4*Serial.word 0+pack y)%16=pack (first y) ∧
      evolved 512 (2^4*Serial.word 1+pack y)%16=pack (second y) ∧
      second (first y)=answer y := by decide +kernel
  exact g a.p a.q a.z a.w

theorem begin_op {x : Row} (h : Present x 0) : read (frame x 512)=first (read x) :=
  act h 512 _ (instructions _).1

theorem finish_op {x : Row} (h : Present x 1) : read (frame x 512)=second (read x) :=
  act h 512 _ (instructions _).2.1

theorem execute {x : Row} (h : footer x) :
    let y := frame x 512
    read y=first (read x) ∧ read (frame x 1024)=second (read y) ∧
      read (frame x 1024)=answer (read x) := by
  have a := begin_op (installed h)
  have b := finish_op (Serial.next (installed h))
  rw [←Ruler.add] at b
  exact ⟨a,b,b.trans ((congrArg second a).trans (instructions _).2.2)⟩

/-- Arbitrary replacement of just the newly written selector suffices
to select the second operation on the genuine intermediate data. -/
theorem selector {x : Row} (h : footer x) (c : Bool) :
    let y := frame x 512
    read (frame (replace y (-30) c) 512)=second {(read y) with p := c} := by
  let y := frame x 512
  have a := Serial.next (installed h)
  have g : Present (replace y (-30) c) 1 := by
    constructor
    · intro i l
      rw [replace,if_neg (by omega)]
      exact a.1 _ l
    intro i l
    rw [replace,if_neg (by omega)]
    exact a.2 _ l
  have w : read (replace y (-30) c)={(read y) with p := c} := by simp [read,replace]
  exact (finish_op g).trans (congrArg second w)

end Rule30.Grid.DelayWord.Five.Tape
