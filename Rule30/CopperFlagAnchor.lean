import Rule30.CopperFlagTime

/-! The seven literal appendants occupy eighteen cells in an otherwise
quiet reference. Its moving header repeats every 128 ticks. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Loop (Setup translated evolve)
open Watched.Control.Motion.Vault (Ray.walk)
def raw := 0x1bc40
def anchor := lay 0 0 (0x24+2048*raw)

theorem calm : Off anchor 0 := silent (k:=0) (by decide +kernel) 0

theorem anchorLower (t : Nat) : Lower (run anchor t) 0 t := by
  induction t with
  | zero => exact Queue.Tower.Sentry.Canal.lower 0 0 _
  | succ t ih => exact ih.next (calm 0 _)

theorem crown : Top anchor 12 raw := by
  have z : Top anchor 1 (0x24+2048*raw) := Queue.Tower.Sentry.Canal.upper 0 0 _
  exact z.higher 11

theorem quietEast (i : Int) (l : 29<i) : anchor i=false := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=12+↑j := ⟨(i-12).toNat,by omega⟩
  rw [crown j]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : raw<2^18)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem ends (t : Nat) (j : Int) (l : 29+↑t<j) : run anchor t j=false := by
  induction t generalizing j with
  | zero => exact quietEast _ (by omega)
  | succ t ih =>
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

set_option maxRecDepth 2048 in
theorem returned : Ray.walk raw 128=raw := by decide +kernel

theorem topReturn {x : Row} {d : Int} (h : Top x d raw) :
    ∀i≥d,frame x 128 i=x i := by
  have e := h.returns (k:=0) (P:=128) (by rw [returned])
  simpa using e

theorem dyad (j : Nat) : 128*2^j%13≠0 := by
  rw [show (128:Nat)=2^7 by decide,←Nat.pow_add]
  exact QueueVeto.Generated.nonzero _

def ref : Clock where
  x := anchor
  d := 12
  P := 128
  E := 0
  B j := Copper.locate anchor 12 0 (128*2^j)
  H := topReturn crown
  L j := Copper.found (anchorLower 0) (by decide) (dyad j)

def rank (k : Nat) := k+1
def distance (k : Nat) := ref.distance (rank k)
def residue (k : Nat) := 30+(128-(49+distance k)%128)%128
def offset (k : Nat) := if residue k%41=0 then residue k+128 else residue k
def lag (k : Nat) := 19+offset k+distance k
def medium (k : Nat) := translated anchor (offset k)
def pos (k : Nat) : Int := ref.tap (rank k)-↑(offset k)

variable (k : Nat)

theorem tapRef : ref.tap (rank k)=12-↑(distance k) := rfl

theorem offsetRange : 30≤offset k ∧ offset k≤285 ∧ offset k%41≠0 := by
  unfold offset residue;split <;> omega

theorem phased : 128∣lag k := by
  have h : 128∣19+residue k+distance k := by unfold residue;omega
  unfold lag offset;split <;> omega

theorem number : pos k+↑(lag k)=31 := by rw [pos,tapRef,lag];omega

theorem priorCrown : pos k<12-↑(offset k) := by
  have h : ref.tap (rank k)<ref.tap 0 := ref.decreasing (by unfold rank;omega)
  rw [show ref.tap 0=12-↑(ref.distance 0) from rfl] at h
  rw [pos];omega

end Rule30.Copper.Flag
