import Rule30.DoubleRelayBobbinTrackLatchJitterStrobeRun
import Rule30.TrackOriginClock

/-! An arbitrary subsequence of the literal Rule 30 reader's timestamps
may be shifted, rescaled and perturbed. Only the resulting dates enter
the receiver. No coordinate, bit or program parameter is supplied. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Origin
open HiddenTile.Ivy.Fifo (Word line)
open TrackOrigin (dates literalClock)
set_option Elab.async false

variable {p : CTS.Program} {w : Word} {r g : Nat → Nat} {a e n : Nat}

def receive (f r : Nat → Nat) (a e i : Nat) := a+2^e*(f (r i)-f (r 0))

theorem transfer (live : ∀i,line p w i≠[]) (r : Nat → Nat) (a e i : Nat) :
    receive (dates p w) r a e i=Strobe.received p w r a (e+(w.length+1)) i := by
  rw [receive,TrackOrigin.date (live _),TrackOrigin.date (live _),Nat.add_sub_add_left,
    ←Nat.mul_sub,←Nat.mul_assoc,←Nat.pow_add]
  rfl

theorem absolute (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1)) (a e i : Nat) :
    receive (dates p w) r (a+2^e*dates p w (r 0)) e i=a+2^e*dates p w (r i) := by
  have l := Missing.ordered b _ _ (Nat.zero_le i)
  have d := Missing.ordered (TrackOrigin.rises live) _ _ l
  rw [receive,Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le d]

variable (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def budget (r : Nat → Nat) (e : Nat) :=
  Read.radius Script.program r (e+((Script.tape q s).length+1))

def Accurate (r : Nat → Nat) (a e : Nat) (g : Nat → Nat) :=
  ∀i,Close (budget q s r e i) (receive (literalClock q s) r a e i) (g i)

theorem calibrated (z : Accurate q s r a e g) :
    Read.Accurate Script.program (Script.tape q s) r a (e+((Script.tape q s).length+1)) g := by
  intro i
  rw [←transfer (TrackOrigin.live q s)]
  exact z i

theorem detects (b : ∀i,r i<r (i+1)) (z : Accurate q s r a e g) (m : Nat) :
    (∃k,m≤k ∧ Read.hits g k=true) ↔ Halts (Two.step q) (Two.stopped q) s :=
  Read.detects (Script.correct q s) b (calibrated q s z) m

theorem windows (b : ∀i,r i<r (i+1)) (z : Accurate q s r a e g)
    (x : Halts (Two.step q) (Two.stopped q) s) :
    ∃m,∀i,m≤i → ∃k,i≤k ∧ k<i+20 ∧ Read.hits g k=true :=
  Read.windows (Script.correct q s) b (calibrated q s z) x

theorem raw (b : ∀i,r i<r (i+1))
    (z : ∀i,Close (budget q s r 0 i) (literalClock q s (r i)) (g i)) (m : Nat) :
    (∃k,m≤k ∧ Read.hits g k=true) ↔ Halts (Two.step q) (Two.stopped q) s := by
  apply detects q s b (a:=0+2^0*literalClock q s (r 0)) (e:=0) _ m
  intro i
  unfold literalClock
  rw [absolute (TrackOrigin.live q s) b,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
  exact z i

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Origin
