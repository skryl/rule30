import Rule30.WatchFifteenCode

/-!
Four clock periods cannot cross an entire block, regardless of its
suffix. This gives a strong lower bound for a slow initialization.
A prefix of two complete blocks remains present at every later
fast-speed observation.
-/
namespace Rule30.Watched.Control.Fifteen.Relay

open Store

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 7000 in
private theorem one_check : ∀ i : Fin 2,
    Short.check 7 0 (fun _ => true) (bits 4) ⟨1+15,[block i.val]⟩=true := by
  decide +kernel

theorem one (x : Nat) : safe 4 (block x)=true :=
  (Short.load (x:=x) (n:=1) rfl (one_check ⟨x%2,by omega⟩)).1

theorem travel (x n k : Nat) :
    safe (4*n) (pack (k+n) x)=true ∧
    go (4*n) (pack (k+n) x)=pack k (fastAfter x n) := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨p,q⟩ := shifted (one x) (k+n)
    rw [Nat.mul_succ,Nat.add_comm (4*n),←Nat.add_assoc,(together _ _ _).1,
      (together _ _ _).2,p,q,Bool.true_and]
    exact ih _

theorem pass (x n : Nat) :
    safe (4*n) (pack n x)=true ∧ arrival n x=fastAfter x n := by
  have p := travel x n 0
  rw [Nat.zero_add,pack] at p
  exact p

theorem lead (x n k : Nat) : arrival n (pack k x)=pack k (arrival n x) := by
  have a := (travel x n k).2
  rw [Nat.add_comm k n,combine] at a
  rw [(pass x n).2]
  exact a

theorem transfer (x n k : Nat) : arrival (n+k) x=arrival k (arrival n x) := by
  have a := (travel x n k).2
  rw [arrival,Nat.mul_add,(together _ _ _).2,Nat.add_comm n k,a,(pass x n).2]
  rfl

theorem staying {y : Nat} {q : Bool} (h : Receiver y q) (d : Nat) :
    Receiver (arrival d y) q := by
  cases q
  · obtain ⟨z,rfl⟩ := h
    rw [lead]
    exact ⟨_,rfl⟩
  rw [(pass _ _).2]
  exact (Fast.drain h d 0).2.2

end Rule30.Watched.Control.Fifteen.Relay
