import Rule30.CouplerCrownBoard

/-! A copy of the real lamp reaches the terminal after at least
2^68 repetitions, on the very same moving tap as its first reading. -/
namespace Rule30.Coupler.Corridor.Crown
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)

def visit (a b : Bool) (k : Nat) := q.P*(stamp (records a b) 62+2^188*k)
def track (a b : Bool) (r t : Nat) := Terminal.ray (depth a b r)+↑t

variable (a b : Bool) (r : Nat)

theorem landed :
    Landing (upper a b r) (depth a b r) q 186 (atStep a b 62) (copies a b r) := by
  intro i _
  rw [←Terminal.retained _ (depth a b r) _ _ (by unfold Terminal.ray;omega),date,
    show pin (depth a b r)+↑i=
      center a b r+(q.tap 187+↑i)+↑(q.P*duration a b r:Nat) by
        unfold center Terminal.ray;rw [date];omega]
  change run (row a b r) (q.P*duration a b r)
    (center a b r+(q.tap 187+↑i)+↑(q.P*duration a b r:Nat))=q.stream _ (q.tap 187+↑i)
  rw [retained _ _ _ _ _ (by omega),echo]

theorem dates : visit a b (copies a b r)=length (depth a b r) := by
  rw [date,strobe];rfl

theorem later (k l : Nat) (h : k<l) : visit a b k<visit a b l :=
  Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)) _) Bobbin.positive

theorem recurrence (k : Nat) :
    run (row a b r) (visit a b k) (track a b r (visit a b k))=(a==b) := by
  have h : live source (input a b) 62 := fun _ l => active a b _ (by omega)
  have eq : launch 0 (input a b)+(stamp (records a b) 62+2^188*k)=
      echoAt 186 (atStep a b 62) k := by
    rw [Bobbin.stamp,←Nat.add_assoc,←Nat.add_assoc]
    exact congrArg (fun m => m+skip 186 false+2^188*k) (Focus.Path.reaches h).2
  rw [track,show Terminal.ray (depth a b r)=center a b r+q.tap 187 by unfold center;omega,
    visit,retained _ _ _ _ _ (Int.le_refl _),eq,Bool.eq_iff_iff,
    show 187=186+1 by rfl,Terminal.echoed,(writes a b).1]
  simp

theorem firstSample :
    moment (records a b) 62<visit a b 0 ∧
    visit a b 0≤moment (records a b) 63 ∧
    (a=b → visit a b 0<moment (records a b) 63) := by
  rw [Bobbin.moment,Bobbin.moment,Bobbin.period]
  unfold visit
  rw [Bobbin.period]
  cases a <;> cases b <;> decide +kernel

theorem arrival : run (row a b r) (length (depth a b r)) (pin (depth a b r))=(a==b) := by
  have v := recurrence a b r (copies a b r)
  rw [dates,track,Terminal.ray,Int.sub_add_cancel] at v
  exact v

theorem before : visit a b 0<length (depth a b r) := by
  rw [←dates]
  exact later a b _ _ (Nat.lt_of_lt_of_le (by decide) (count ..))

end Rule30.Coupler.Corridor.Crown
