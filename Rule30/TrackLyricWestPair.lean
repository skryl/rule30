import Rule30.TrackLyricWestPhoto

/-! Each offset is visited twice. Read B before A, and put the
resulting B bit in the low part of the date for A. The first nonzero
pair is 11 on a high, 01 on a low and 10 on empty, in A/B order. -/
namespace Rule30.TrackLyric.West.Slots
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open TrackPairRead.Serial (offset)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1100

def stage (live : Bool) := 4*live.toNat
def second (live b : Bool) := stage live+1+b.toNat
def bBit (p : CTS.Program) (f : Nat → Bool) (q i : Nat) (live : Bool) :=
  f (date p q i (stage live))
def aBit (p : CTS.Program) (f : Nat → Bool) (q i : Nat) (live : Bool) :=
  f (date p q i (second live (bBit p f q i live)))
def pair (p : CTS.Program) (f : Nat → Bool) (q i : Nat) (live : Bool) :=
  (aBit p f q i live,bBit p f q i live)

variable {p : CTS.Program} {w v : Word} {q k i : Nat}

theorem rangeB (live : Bool) : stage live<8 := by cases live <;> decide
theorem rangeA (live b : Bool) : second live b<8 := by cases live <;> cases b <;> decide

theorem value (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v)
    (g : i<span p q) (live : Bool) :
    let a := Queue.panel p
    let z := a.deck (3*k) v
    let x := TrackPairRead.Serial.offset a i
    pair p (signal p ((Queue.code p).row w)) q i live =
      (TrackPairRead.a a z (3*k) x,TrackPairRead.b a z (3*k) x) := by
  have r (b : Bool) : ¬second live b%4=0 := by cases live <;> cases b <;> decide
  have s : stage live%4=0 := by cases live <;> decide
  unfold pair aBit
  rw [visible p h g (rangeA ..)]
  simp only [bBit,visible p h g (rangeB live),picture,if_neg (r _),if_pos s,
    TrackPairRead.a,TrackPairRead.b]

theorem stopColumn (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v)
    (live : Bool) :
    let f := signal p ((Queue.code p).row w)
    ∃i,i<span p q ∧ pair p f q i live=TrackPairRead.code v.head? ∧
      ∀j,j<i → pair p f q j live=(false,false) := by
  let a := Queue.panel p
  let d := if v.head?=some true then 1 else 2
  let i := (a.source-a.tap (3*k+d)-1).toNat
  have m := TrackPairRead.answer a (3*k) v
  change TrackPairRead.first a.source (TrackPairRead.a a (a.deck (3*k) v) (3*k))
    (TrackPairRead.b a (a.deck (3*k) v) (3*k)) (a.tap (3*k+d))
    (TrackPairRead.code v.head?).1 (TrackPairRead.code v.head?).2 at m
  have l := m.1
  have j := TrackPairRead.far a (3*k) d (by unfold d;split <;> decide)
  have b : i<span p q := by
    apply Nat.lt_trans _ (space p h)
    change i<TrackPairRead.size a (3*k)
    unfold i;omega
  have e : TrackPairRead.Serial.offset a i=a.tap (3*k+d) := by
    unfold TrackPairRead.Serial.offset i;omega
  refine ⟨i,b,?_,?_⟩
  · rw [value p h b]
    change (_,_) = _
    rw [show TrackPairRead.Serial.offset (Queue.panel p) i=a.tap (3*k+d) from e]
    exact Prod.ext m.2.2.1 m.2.2.2.1
  intro n u
  rw [value p h (Nat.lt_trans u b)]
  have x := m.2.2.2.2 (TrackPairRead.Serial.offset a n)
    (by unfold TrackPairRead.Serial.offset;unfold i at u;omega)
    (by unfold TrackPairRead.Serial.offset;omega)
  exact Prod.ext x.1 x.2

end Rule30.TrackLyric.West.Slots
