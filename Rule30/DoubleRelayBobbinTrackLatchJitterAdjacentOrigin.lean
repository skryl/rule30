import Rule30.DoubleRelayBobbinTrackLatchJitterAdjacentRun
import Rule30.DoubleRelayBobbinTrackLatchJitterOrigin

/-! Direct specialization to arbitrary subsequences of literal strobe
dates of the fixed script interpreter. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Origin
open HiddenTile.Ivy.Fifo (line)
open TrackOrigin (literalClock)
set_option Elab.async false

variable {r g : Nat → Nat} {a e n : Nat}
variable (q : Fin n → Two.Instr (Fin n)) (x : Two.Config (Fin n))

def scale (e : Nat) := e+((Script.tape q x).length+1)
def radius (r : Nat → Nat) (e : Nat) := budget true Script.program r (scale q x e)

def Observed (r : Nat → Nat) (a e : Nat) (g : Nat → Nat) :=
  ∀i,Close (radius q x r e i) (Jitter.Origin.receive (literalClock q x) r a e i) (g i)

theorem calibrated (z : Observed q x r a e g) :
    Accurate true Script.program r (scale q x e)
      (dates true Script.program (Script.tape q x) r a (scale q x e)) g := by
  intro i
  rw [dates,if_pos rfl,scale,←Jitter.Origin.transfer (TrackOrigin.live q x)]
  exact z i

theorem raw (b : ∀i,r i<r (i+1))
    (z : ∀i,Close (radius q x r 0 i) (literalClock q x (r i)) (g i)) :
    Observed q x r (0+2^0*literalClock q x (r 0)) 0 g := by
  intro i
  unfold literalClock
  rw [Jitter.Origin.absolute (TrackOrigin.live q x) b,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
  exact z i

theorem spacing_exact (b : ∀i,r i<r (i+1)) (z : Observed q x r a e g) (i : Nat) :
    spacing true g i=r (i+1)-r i :=
  count (valid (Script.correct q x) b true a (scale q x e)) (calibrated q x z) i

theorem head (b : ∀i,r i<r (i+1)) (z : Observed q x r a e g) (i : Nat) :
    high (gap true g i)=(line Script.program (Script.tape q x) (r i)).headD false ∧
      (next (gap true g i)=true ↔ r (i+1)=r i+1) :=
  observed (Script.correct q x) b (calibrated q x z) i

theorem detected (b : ∀i,r i<r (i+1)) (z : Observed q x r a e g) (m : Nat) :
    (∃i,m≤i ∧ hits true g i=true) ↔ Halts (Two.step q) (Two.stopped q) x :=
  detects (Script.correct q x) b (calibrated q x z) m

theorem waiting (b : ∀i,r i<r (i+1)) (z : Observed q x r a e g)
    (t : Halts (Two.step q) (Two.stopped q) x) :
    ∃m,∀i,m≤i → ∃k,i≤k ∧ k<i+20 ∧ hits true g k=true :=
  windows (Script.correct q x) b (calibrated q x z) t

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Origin
