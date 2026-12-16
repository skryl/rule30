import Rule30.QueueVetoWindowCount

/-! Width alone supplies a whole interval of phase choices. Every
choice follows the actual generated launch on every label. For a
marked label even the end of the local response is strictly before
the next command. The different launch ages are not installer inputs. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192

def socket : Copper.GuardFork.Socket := ⟨program,0,0,0⟩
def rate := socket.period
def scale (n : Nat) := 2^index n
def size (n : Nat) := 2^extent n
def unit (n : Nat) := rate*scale n
def half (n : Nat) := rate*2^(index n+1)
def flight (n : Nat) := 2*half n
def cut (n : Nat) : Int := -2*↑(flight n)
def resolve (n : Nat) := 9*n+10
def cue (n k : Nat) := scale n*(1+4*(size n+1+k))
def release (n k : Nat) := rate*cue n k
def opening (n k : Nat) := release n k-resolve n
def land (n k : Nat) := release n k+flight n
def trigger (n k : Nat) := land n k+2
def tick (w : Word) := rate*moment w

theorem speed : 0<rate := socket.clock.positive
theorem growth (n : Nat) : index n=512*n+112 := by
  unfold index pass nextSize initialSize;omega

theorem wide (n : Nat) : index n<scale n := Nat.lt_two_pow_self
theorem big (n : Nat) : 16≤size n :=
  Nat.pow_le_pow_right (by decide : 0<2) (show 4≤extent n by unfold extent;omega)
theorem enough (n : Nat) : 100+resolve n≤unit n := by
  have z : scale n≤unit n := Nat.le_mul_of_pos_left _ speed
  have y := wide n
  rw [growth] at y
  unfold resolve;omega

theorem duration (n : Nat) : half n=2*unit n ∧ flight n=4*unit n := by
  have e : half n=2*unit n := by
    rw [half,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2];rfl
  rw [flight,e];omega

theorem week (n k : Nat) : release n k=unit n*(1+4*(size n+1+k)) := by
  rw [release,cue,←Nat.mul_assoc];rfl

theorem follow (w : Word) (k : Nat) : tick w<opening w.length k := by
  let n := w.length
  have g := (Queue.Binary.bounds (tape w)).2
  rw [(front w).2.1,Nat.pow_succ] at g
  have z := Nat.mul_le_mul_left (unit n)
    (show 2*body (tape w)+5+4≤1+4*(size n+1+k) by unfold n size;omega)
  rw [Nat.mul_add (unit n) (2*body _+5)] at z
  have y := enough n
  rw [opening,week,tick,moment,age,←Nat.mul_assoc]
  change unit n*(2*body (tape w)+5)<unit n*(1+4*(size n+1+k))-resolve n
  omega

theorem opened (n k : Nat) : opening n k+resolve n=release n k := by
  have g : unit n≤release n k := by rw [week];exact Nat.le_mul_of_pos_right _ (by omega)
  have := enough n
  unfold opening;omega

theorem residue (w : Word) (k : Nat) :
    ∃ m, release w.length k=tick w+half w.length*(2*m+(parity w).toNat) := by
  let n := w.length
  obtain ⟨u,e⟩ := (front w).2.2
  have g := (Queue.Binary.bounds u).2
  rw [←(show ((!(parity w))::u).length=u.length+1 from rfl),←e,(front w).2.1] at g
  refine ⟨size n-1+k-body u,?_⟩
  rw [week,tick,moment,age,←Nat.mul_assoc,(duration _).1,Nat.mul_comm 2 (unit _),
    Nat.mul_assoc (unit _),e,body]
  change unit n*_=unit n*_+unit n*_
  rw [←Nat.mul_add]
  congr 1
  cases parity w <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,
    Bool.toNat_false] <;> unfold n size <;> omega

theorem latest (n k : Nat) (l : k≤size n) :
    trigger n k+72<unit n*size n*42 := by
  have a := enough n
  have h := Nat.mul_le_mul_left (unit n) (show 1+4*(size n+1+k)+4+1≤size n*42 by
    have := big n;omega)
  rw [Nat.mul_add _ _ 1,Nat.mul_add _ _ 4,Nat.mul_one,←Nat.mul_assoc (unit n) (size n)] at h
  rw [trigger,land,week,(duration _).2]
  omega

end Rule30.QueueVeto.Window
