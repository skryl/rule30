import Rule30.ForwardLoomBobbinDriftControl

/-! The middle region waits at four and releases one arbitrary
continuation. Its size is linear in the desired continuation even
when the waiting time grows. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Drift
set_option Elab.async false

def emit (r : Digit) : Tape := shifts (distance 4 r)++[0]++shifts (distance r 4)

theorem emit_ok (r : Digit) : Wait 1 (emit r) [r] := by
  unfold Wait Sends
  decide +revert +kernel

theorem emit_size (r : Digit) : (emit r).length≤6 := by decide +revert

def single (w : Tape) := w.flatMap emit

theorem single_ok (w : Tape) : Wait 1 (single w) w := by
  induction w with
  | nil => exact Sends.empty _
  | cons r w ih =>
    rw [single,List.flatMap_cons]
    exact (emit_ok r).join ih

theorem single_size (w : Tape) : (single w).length≤6*w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons r w ih =>
    rw [single,List.flatMap_cons,List.length_append,List.length_cons,←single]
    have a := emit_size r
    omega

def deposit : Nat → Tape → Tape
  | 0,w => w
  | 1,w => single w
  | k+2,w => delay (k/2) (if k%2=0 then w else single w)

theorem deposit_ok (n : Nat) (w : Tape) : Wait n (deposit n w) w := by
  match n with
  | 0 => exact ⟨rfl,rfl⟩
  | 1 => exact single_ok _
  | k+2 =>
    rw [deposit]
    split
    · have e := delay_ok (k/2) w
      rwa [show 2*(k/2+1)=k+2 by omega] at e
    have e := Sends.thenRun (delay_ok (k/2) (single w)) (single_ok w)
    rw [Wait,show k+2=2*(k/2+1)+1 by omega,flat.add]
    exact e

def price (n : Nat) := if n%2=0 then 5 else 30

theorem deposit_size (n : Nat) (w : Tape) :
    (deposit n w).length≤30*((n+1)/2)^3+price n*w.length := by
  match n with
  | 0 =>
    change w.length≤0+5*w.length
    omega
  | 1 =>
    change (single w).length≤30+30*w.length
    have := single_size w
    omega
  | k+2 =>
    have a := Nat.pow_le_pow_left (show max 1 (k/2)≤(k+2+1)/2 by omega) 3
    have b := Nat.pow_le_pow_left (show 1≤(k+2+1)/2 by omega) 3
    rw [deposit,price,show (k+2)%2=k%2 by omega]
    split
    · have h := delay_size (k/2) w
      omega
    have h := delay_size (k/2) (single w)
    have f := single_size w
    omega

def convert (s t w : Tape) :=
  control false s++deposit s.length w++control true t

/-- Prescribe both boundary histories and all the final descendants. -/
theorem realizes (s t w : Tape) (l : s.length=t.length) :
    Sends s (convert s t w) t w := by
  have a : Sends s (control false s) (flat s.length) [] := erased false s
  have b : Sends (flat t.length) (control true t) t [] := erased true t
  rw [←l] at b
  have h := (a.join (deposit_ok s.length w)).join b
  rw [List.nil_append,List.append_nil] at h
  exact h

theorem size (s t w : Tape) (l : s.length=t.length) :
    (convert s t w).length≤60*((s.length+1)/2)^3+price s.length*w.length := by
  have a := cost false s
  have b := cost true t
  rw [←l] at b
  have c := deposit_size s.length w
  rw [convert,List.length_append,List.length_append]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Drift
