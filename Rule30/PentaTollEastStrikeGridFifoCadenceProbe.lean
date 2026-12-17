import Rule30.PentaTollEastStrikeGridFifoCadenceBoard
import Rule30.TrackAriaResult
import Rule30.TrackLyricSlew

/-! Round an authenticated command date down on a coarser dyadic grid
and add five or six grid steps to normalize the tap's polarity. No
digit of the live date selects the polarity. The high bit of the
resulting physical cell distinguishes tapes of length at most m. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Probe
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Cycle (Board)
open TrackTriplet (rest)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 850

def offset (c : Clock) (d : Nat) : Nat := if c.x (c.tap d) then 6 else 5
def round (c : Clock) (d u : Nat) := 2^d*(u/2^d+offset c d)
def rank (m k : Nat) := 3*k+(3*m+2)

theorem toggle (c : Clock) (d u : Nat) :
    c.row (round c d u) (c.tap d)=true ↔ u/2^d%2=0 := by
  rw [round,←Nat.zero_add (2^d*_),c.stride,c.zero,offset]
  cases c.x (c.tap d) <;> simp <;> omega

theorem calibrated (c : Clock) (m k : Nat) (u : Word) :
    c.row (round c (rank m k) (Queue.launch (3*k) u)) (c.tap (rank m k))=true ↔
      u.length≤m := by
  rw [toggle,Queue.formula,rank,Nat.pow_add 2 (3*k),←Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),TrackLyric.Slew.digit m u 1 (by decide)]
  split <;> simp_all

theorem clearance (c : Clock) (d u : Nat) :
    u+4*2^d<round c d u ∧ round c d u≤u+6*2^d := by
  have := Nat.mod_add_div u (2^d)
  have := Nat.mod_lt u (Nat.two_pow_pos d)
  rw [round,Nat.mul_add,offset]
  split <;> omega

variable {P w : Word} {H : Prop} (a : Board P w)

def tick (m k : Nat) := a.device.P*round a.device (rank m k) (date a k)
def pin (m k : Nat) := a.device.tap (rank m k)+↑(tick a m k)
def sample (m k : Nat) := run a.x (tick a m k) (pin a m k)

theorem measures (h : Latch.Emitter P w H) (m k : Nat) :
    sample a m k=true ↔ (rest P w k).length≤m := by
  change a.device.row (round a.device (rank m k) (date a k)) (a.device.tap (rank m k))=true ↔ _
  rw [authentic a h,calibrated]

theorem silent (h : Latch.Emitter P w H) (no : ¬H) (k : Nat) :
    sample a 8 k=false := by
  have t : 10<(rest P w k).length := TrackAria.silence h no k
  exact Bool.eq_false_iff.mpr (fun e => by have := (measures a h _ _).mp e;omega)

theorem recurring (h : Latch.Emitter P w H) (yes : H) :
    ∃j,∀i,sample a 8 (j+40*i)=true := by
  obtain ⟨j,g⟩ := TrackAria.repeating h yes
  refine ⟨j,fun i => (measures a h _ _).mpr ?_⟩
  exact Nat.le_of_eq (g i)

theorem detect (h : Latch.Emitter P w H) (cut : Nat) :
    (∃k,cut≤k ∧ sample a 8 k=true) ↔ H := by
  constructor
  · rintro ⟨k,_,f⟩
    exact Classical.byContradiction fun n => by rw [silent a h n k] at f;contradiction
  intro yes
  obtain ⟨j,g⟩ := recurring a h yes
  exact ⟨j+40*cut,by omega,g cut⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Probe
