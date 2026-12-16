import Rule30.ForwardLoomBobbinDriftSource

/-! A timer for odd lengths. Put the odd sweep in the short timing
words rather than the payload. Five residues per requested letter
now suffice for either parity, at every delay. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Recover
open Drift
set_option Elab.async false

def once (k : Nat) := shifts 4++List.replicate k (0 : Digit)++[3]

theorem once_ok (k : Nat) (h : k≤3) : Wait 1 (once k) (shifts k) := by
  have e : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  unfold Wait Sends
  rcases e with rfl|rfl|rfl|rfl <;> decide +kernel

def timer : Nat → Nat → Tape
  | 0,k => once k
  | n+1,k => Drift.delay ((n+1)/2) (timer (n-(n+1)/2) k)
termination_by n _ => n
decreasing_by omega

theorem timer_ok (n k : Nat) (h : k≤3) : Wait (2*n+1) (timer n k) (shifts k) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [timer];exact once_ok k h
    | j+1 =>
      have a := ih (j-(j+1)/2) (by omega)
      have b := Sends.thenRun (delay_ok ((j+1)/2) _) a
      rw [timer,Wait,show 2*(j+1)+1=2*((j+1)/2+1)+(2*(j-(j+1)/2)+1) by omega,flat.add]
      exact b

theorem timer_size (n k : Nat) (h : k≤3) : (timer n k).length≤13*(n+1)^3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [timer,once,shifts,List.length_append,List.length_replicate,
        List.length_cons,List.length_nil]
      omega
    | j+1 =>
      have a := ih (j-(j+1)/2) (by omega)
      have b := delay_size ((j+1)/2) (timer (j-(j+1)/2) k)
      have c := scale (m:=j-(j+1)/2+1) (n:=j+1+1) (by omega)
      have d := scale (m:=max 1 ((j+1)/2)) (n:=j+1+1) (by omega)
      have e := scale (m:=1) (n:=j+1+1) (by omega)
      rw [timer]
      omega

def slot (n : Nat) (w : Tape) := timer n 2++encode (2*n+1) 4 w++timer n 3

theorem slot_ok (n : Nat) (w : Tape) : Wait (2*n+3) (slot n w) w := by
  have x := Sends.thenRun (timer_ok n 2 (by decide))
    (show Sends [4,4] (shifts 2) [1,4] [] from ⟨rfl,rfl⟩)
  have y := Sends.thenRun (timer_ok n 3 (by decide))
    (show Sends [1,4] (shifts 3) [4,4] [] from ⟨rfl,rfl⟩)
  have z := (x.join (encode_ok (2*n+1) 4 w)).join y
  rw [List.nil_append,List.append_nil] at z
  rw [Wait,show 2*n+3=(2*n+1)+2 by omega,flat.add]
  exact z

theorem slot_size (n : Nat) (w : Tape) :
    (slot n w).length≤26*(n+1)^3+5*w.length+4 := by
  have a := timer_size n 2 (by decide)
  have b := timer_size n 3 (by decide)
  have c := encode_size (2*n+1) 4 w
  rw [slot,List.length_append,List.length_append]
  omega

def store : Nat → Tape → Tape
  | 0,w => w
  | 1,w => Exact.key 4 ⟨4,w⟩
  | k+2,w => if k%2=0 then Drift.delay (k/2) w else slot (k/2) w

theorem store_ok (n : Nat) (w : Tape) : Wait n (store n w) w := by
  match n with
  | 0 => exact ⟨rfl,rfl⟩
  | 1 => exact Sends.row (Exact.unlock 4 ⟨4,w⟩)
  | k+2 =>
    rw [store]
    split
    · have e := delay_ok (k/2) w
      rwa [show 2*(k/2+1)=k+2 by omega] at e
    have e := slot_ok (k/2) w
    rwa [show 2*(k/2)+3=k+2 by omega] at e

theorem store_size (n : Nat) (w : Tape) :
    (store n w).length≤30*((n+1)/2)^3+5*w.length := by
  match n with
  | 0 =>
    change w.length≤0+5*w.length
    omega
  | 1 =>
    rw [store,Exact.key,middle,List.length_map]
    have a := Fifo.cost 4 4 w
    change (steer 4 4 w).length≤30+5*w.length
    omega
  | k+2 =>
    have a := Nat.pow_le_pow_left (show max 1 (k/2)≤(k+2+1)/2 by omega) 3
    have b := Nat.pow_le_pow_left (show 1≤(k+2+1)/2 by omega) 3
    have c := Nat.pow_le_pow_left (show k/2+1≤(k+2+1)/2 by omega) 3
    rw [store]
    split
    · have h := delay_size (k/2) w
      omega
    have h := slot_size (k/2) w
    omega

def code (s t w : Tape) := control false s++store s.length w++control true t

theorem realizes (s t w : Tape) (l : s.length=t.length) : Sends s (code s t w) t w := by
  have a : Sends s (control false s) (flat s.length) [] := erased false s
  have b : Sends (flat t.length) (control true t) t [] := erased true t
  rw [←l] at b
  have h := (a.join (store_ok s.length w)).join b
  rw [List.nil_append,List.append_nil] at h
  exact h

theorem cost (s t w : Tape) (l : s.length=t.length) :
    (code s t w).length≤60*((s.length+1)/2)^3+5*w.length := by
  have a := Drift.cost false s
  have b := Drift.cost true t
  rw [←l] at b
  have c := store_size s.length w
  rw [code,List.length_append,List.length_append]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Recover
