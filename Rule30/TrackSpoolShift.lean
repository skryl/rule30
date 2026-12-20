import Rule30.TrackSpoolDepth

/-! Exact run of a zero queue. Pack the carry as the low bit
of 2 times the length minus the carry. A complete X-Y turn is
then ordinary division by two, including at the last singleton.
The phase-high empty state is intentionally outside this encoding. -/
namespace Rule30.TrackSpool.Shift
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def phase (j : Nat) := decide (j%2=1)
def size (j : Nat) := (j+1)/2
def queue (j : Nat) : Weave.State := (phase j,Choice.zeros (size j))

theorem even (n : Nat) : queue (2*n)=(false,Choice.zeros n) := by
  rw [queue,phase,size,decide_eq_false (by omega),show (2*n+1)/2=n by omega]

theorem odd (n : Nat) : queue (2*n+1)=(true,Choice.zeros (n+1)) := by
  rw [queue,phase,size,decide_eq_true (by omega),show (2*n+1+1)/2=n+1 by omega]

theorem high (n : Nat) (h : 0<n) : queue (2*n-1)=(true,Choice.zeros n) := by
  rw [queue,phase,size,decide_eq_true (by omega),show (2*n-1+1)/2=n by omega]

theorem step (j : Nat) : machine.turn (queue j)=queue (j/2) := by
  obtain ⟨n,e⟩ : ∃n,j=2*n ∨ j=2*n+1 := ⟨j/2,by omega⟩
  rcases e with rfl|rfl
  · rw [even,machine,Track.halve,Choice.discard,Choice.zeros,List.length_replicate,
      show 2*n/2=n by omega];rfl
  rw [odd,machine,Track.substitute,show (Choice.zeros (n+1)).tail=Choice.zeros n from rfl,
    Choice.discard,Choice.produce,Choice.zeros,List.length_replicate,
    show (2*n+1)/2=n by omega,show decide ((n+1)%2=0)=decide (n%2=1) by exact decide_eq_decide.mpr (by omega)]
  rfl

theorem turns (j k : Nat) : machine.state (queue j) k=queue (j/2^k) := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.div_one];rfl
  | succ k ih => rw [Weave.Machine.state,ih,step,Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem empty (j : Nat) : (queue j).2=[] ↔ j=0 := by
  simp [queue,Choice.zeros,size];omega

theorem done (j k : Nat) : (machine.state (queue j) k).2=[] ↔ j<2^k := by
  rw [turns,empty,←Nat.lt_one_iff,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.one_mul]

theorem epoch {s : Window.Config} {i j : Nat}
    (h : Code.epoch s i=Weave.start table (queue j)) (k : Nat) :
    Code.epoch s (i+2*k)=Weave.start table (queue (j/2^k)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Code.epoch,Code.epoch,ih,Weave.first,Weave.second]
    change Weave.start table (Weave.turn machine.compile _)=_
    rw [Weave.Machine.exactly,step,Nat.div_div_eq_div_mul,Nat.pow_succ]

end Rule30.TrackSpool.Shift
