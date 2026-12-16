import Rule30.TrackLyricWestRapidPath

/-! Each command scans B and A, in this order, until the first nonzero
pair. The proof uses a tap to locate that pair. Neither the path nor
the observer computes a tap. No preservation beyond the pair is needed. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1150

def shift (live : Bool) := 4*live.toNat
def pair (p : CTS.Program) (f : Nat → Bool) (q i : Nat) (live : Bool) :=
  (f (date p q i (shift live+1)),f (date p q i (shift live)))
def trace (p : CTS.Program) (w : Word) := signal p ((Queue.code p).row w)

variable {p : CTS.Program} {w v : Word} {q i j k d : Nat}

theorem plenty (live : Bool) : shift live+1<8 := by cases live <;> decide

theorem multiples (h : q+(Queue.body w+1)=scale k v) : 2^(3*k+3) ∣ pitch q := by
  have x : 2^(3*k+3)≤pitch q := by
    have := Slots.power h
    have := large q
    rw [Nat.pow_add,Nat.pow_mul,show (2:Nat)^3=8 by rfl]
    omega
  rw [pitch,stride,show (64:Nat)=2^6 by decide,←Nat.pow_add] at x ⊢
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp x)

theorem visible (h : q+(Queue.body w+1)=scale k v) (l : i<Slots.span p q) (s : d<8)
    (g : (Queue.panel p).tap (3*k+3)<TrackPairRead.Serial.offset (Queue.panel p) i) :
    trace p w (date p q i d)=Slots.picture p k v i d := by
  have a : path p (date p q i d)=TrackPairRead.Serial.offset (Queue.panel p) i+↑(date p q i d) := by
    rw [path,(decode l s).2.1,TrackPairRead.Serial.offset,Slots.origin]
    omega
  rw [trace,signal,a,date]
  change (Queue.panel p).after ((Queue.code p).row w) (strobe p q i d)
    (TrackPairRead.Serial.offset (Queue.panel p) i)=_
  obtain ⟨r,b⟩ := multiples h
  have e : Queue.launch 0 w+q=Queue.launch (3*k) v := by
    rw [Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.add_comm,launch];exact h
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,(Queue.panel p).clock,strobe,Nat.add_comm
    (pitch q*Slots.exponent p q i d),←Nat.add_assoc,b,Nat.mul_assoc (2^_),
    (Queue.panel p).periodic _ _ _ _ g,Slots.lag,Digits.decoded h,←Nat.add_assoc,e]
  unfold Slots.picture
  dsimp only
  rw [Queue.Panel.deck,(Queue.panel p).clock,Nat.pow_mul]

theorem photos (h : q+(Queue.body w+1)=scale k v)
    (l : i<Slots.span p q) (live : Bool)
    (g : (Queue.panel p).tap (3*k+3)<TrackPairRead.Serial.offset (Queue.panel p) i) :
    let a := Queue.panel p
    let z := a.deck (3*k) v
    let x := TrackPairRead.Serial.offset a i
    pair p (trace p w) q i live =
      (TrackPairRead.a a z (3*k) x,TrackPairRead.b a z (3*k) x) := by
  have r : ¬(shift live+1)%4=0 := by cases live <;> decide
  have s : shift live%4=0 := by cases live <;> decide
  simp only [pair,visible h l (plenty live) g,visible h l (Nat.lt_of_succ_lt (plenty live)) g,
    Slots.picture,if_neg r,if_pos s,TrackPairRead.a,TrackPairRead.b]

theorem first (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v) (live : Bool) :
    ∃i,i<Slots.span p q ∧ pair p (trace p w) q i live=TrackPairRead.code v.head? ∧
      ∀j,j<i → pair p (trace p w) q j live=(false,false) := by
  let a := Queue.panel p
  let d := if v.head?=some true then 1 else 2
  let i := (a.source-a.tap (3*k+d)-1).toNat
  have m := TrackPairRead.answer a (3*k) v
  change TrackPairRead.first a.source (TrackPairRead.a a (a.deck (3*k) v) (3*k))
    (TrackPairRead.b a (a.deck (3*k) v) (3*k)) (a.tap (3*k+d))
    (TrackPairRead.code v.head?).1 (TrackPairRead.code v.head?).2 at m
  have l := m.1
  have j := TrackPairRead.far a (3*k) d (by unfold d;split <;> decide)
  have b : i<Slots.span p q := by
    apply Nat.lt_trans _ (Slots.space p h)
    change i<TrackPairRead.size a (3*k)
    unfold i;omega
  have e : TrackPairRead.Serial.offset a i=a.tap (3*k+d) := by unfold TrackPairRead.Serial.offset i;omega
  have r : a.tap (3*k+3)<TrackPairRead.Serial.offset a i := by
    rw [e]
    exact a.decreasing (by unfold d;split <;> omega)
  refine ⟨i,b,?_,?_⟩
  · rw [photos h b live r]
    change (_,_) = _
    rw [show TrackPairRead.Serial.offset (Queue.panel p) i=a.tap (3*k+d) from e]
    exact Prod.ext m.2.2.1 m.2.2.2.1
  intro n u
  have f : TrackPairRead.Serial.offset a i<TrackPairRead.Serial.offset a n := by unfold TrackPairRead.Serial.offset;omega
  have y : TrackPairRead.Serial.offset a n<a.source := by unfold TrackPairRead.Serial.offset;omega
  rw [photos h (Nat.lt_trans u b) live (Int.lt_trans r f)]
  rw [e] at f
  have x := m.2.2.2.2 _ f y
  exact Prod.ext x.1 x.2

end Rule30.TrackLyric.West.Rapid
