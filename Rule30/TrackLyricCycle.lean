import Rule30.DoubleRelayBobbinTrackLatchRules

/-! All sixteen five-bit words with a high middle bit stay well above
the short-queue threshold for the editable latch payload 010. -/
namespace Rule30.TrackLyric.Cycle
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 12000

def program := Latch.table [false,true,false]
def tape (a b c d : Bool) := Weave.input [a,b,true,c,d]
def state (a b c d : Bool) := CTS.initial program (tape a b c d)

def wide (x : CTS.Config program) : Nat → Bool
  | 0 => true
  | n+1 => decide (23≤x.tape.length) && wide (CTS.next x) n

theorem below {x : CTS.Config program} {n : Nat} (h : wide x n=true)
    (k : Nat) (l : k<n) : 23≤(iterateSource CTS.next x k).tape.length := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    rw [wide,Bool.and_eq_true,decide_eq_true_eq] at h
    cases k with
    | zero => exact h.1
    | succ k => exact ih h.2 k (by omega)

/-- Equal tape and phase at commands 208 and 392, not just equal lengths. -/
def test (x : CTS.Config program) :=
  let y := iterateSource CTS.next x 208
  let z := iterateSource CTS.next x 392
  wide x 392 && y.phase==z.phase && y.tape==z.tape

set_option maxHeartbeats 12000000 in
theorem checked : ∀a b c d,test (state a b c d)=true := by decide +kernel

private theorem agree {x y : CTS.Config program} (e : x.phase=y.phase) (f : x.tape=y.tape) :
    x=y := by
  cases x
  cases y
  simp_all

theorem returns (a b c d : Bool) :
    iterateSource CTS.next (state a b c d) 208=iterateSource CTS.next (state a b c d) 392 := by
  have h := checked a b c d
  simp only [test,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨_,e⟩,f⟩ := h
  exact agree e f

theorem never (a b c d : Bool) (k : Nat) :
    23≤(line program (tape a b c d) k).length := by
  change 23≤(iterateSource CTS.next (state a b c d) k).tape.length
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k<392
    · have h := checked a b c d
      simp only [test,Bool.and_eq_true] at h
      exact below h.1.1 k e
    rw [show k=392+(k-392) by omega,Code.plus,←returns a b c d,←Code.plus]
    exact ih _ (by omega)

end Rule30.TrackLyric.Cycle
