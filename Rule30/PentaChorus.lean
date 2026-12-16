import Rule30.PentaContactDate

/-! Give both the head and empty probes arbitrarily many retries.
Thirteen consecutive retries always include a sample at time 1 mod 26.
The observer uses its previous two registers to select a retry. -/
namespace Rule30.Penta.Chorus
open Rotor.Front.Pair.Compass
open Queue (launch skip limit data panel)
open Queue.Flare
open HiddenTile.Ivy.Fifo (Word line table)
open TrackOrigin (board)
open DoubleRelay.Bobbin.Track
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n r : Nat) (e : Bool)

/-- Solve z + 2^j × k = 0 modulo 13 with 0 ≤ k < 13. -/
def align : Nat → Nat → Nat
  | 0,z => (13-z%13)%13
  | j+1,z => align j (7*z)

theorem aligns (j z : Nat) : align j z<13 ∧ (z+2^j*align j z)%13=0 := by
  induction j generalizing z with
  | zero => rw [align,Nat.pow_zero,Nat.one_mul];omega
  | succ j ih =>
    have h := ih (7*z)
    rw [align,Nat.pow_succ,Nat.mul_right_comm]
    omega

/-- True chooses the empty bit. False chooses the head bit. -/
def rank := 3*n + if e then 2 else 1
def ray := (board c w).tap (rank n e)
def value := if e then Observer.alarm c p w n 0 else Observer.bit c p w n

def start := (Observer.clock c p w n).elapsed +
  if e then Retry.delay (board c w) (3*n) else skip (3*n) false

def offset := start c p w n e + 2^(3*n+3)*r
def copy := r+align (3*n+3) (offset c p w n r e)
def tick := (board c w).P*offset c p w n (copy c p w n r e) e + 1
def pin := ray c w n e+↑(tick c p w n r e)

theorem chosen : r≤copy c p w n r e ∧ copy c p w n r e≤r+12 := by
  have := (aligns (3*n+3) (offset c p w n r e)).1
  unfold copy
  omega

theorem hour : tick c p w n r e%26=1 := by
  have g : offset c p w n (copy c p w n r e) e%13=0 := by
    rw [copy,offset,Nat.mul_add,←Nat.add_assoc]
    exact (aligns ..).2
  have h : 2 ∣ (board c w).P := by
    rw [TrackOrigin.scale,Nat.pow_succ']
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right ..) _
  obtain ⟨i,f⟩ := h
  obtain ⟨j,q⟩ := Nat.dvd_of_mod_eq_zero g
  rw [tick,f,q,show 2*i*(13*j)=26*(i*j) by rw [show 26=2*13 by decide];ac_rfl]
  omega

theorem atStart :
    Ruler.frame (Observer.row c w) ((board c w).P*start c p w n e+1)
        (ray c w n e)=value c p w n e := by
  cases e
  · simp only [start,ray,rank,value,if_false,Bool.false_eq_true,Nat.mul_add]
    rw [Nat.add_right_comm]
    rfl
  simp only [start,ray,rank,value,if_true,Nat.mul_add,Observer.alarm,Observer.site,
    Observer.date,Observer.opened,Retry.alarmDelay,Nat.mul_zero,Nat.add_zero]
  rw [Nat.add_right_comm];rfl

theorem deck (j : Nat) :
    Ruler.frame (Observer.row c w) ((board c w).P*j+1)=(board c w).stream j := by
  rw [Observer.row,TrackOrigin.literalRow,(board c w).fromSeed];rfl

theorem actual :
    run (Observer.row c w) (tick c p w n r e) (pin c p w n r e)=value c p w n e := by
  change Ruler.frame _ (tick c p w n r e) (ray c w n e)=_
  rw [tick,deck,←atStart,deck]
  exact (board c w).periodic _ (3*n+3) _ _ ((board c w).decreasing
    (by unfold rank; split <;> omega))

end Rule30.Penta.Chorus
