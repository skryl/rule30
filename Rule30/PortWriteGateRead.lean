import Rule30.PortWriteGateSeparate

/-!
Count past operations and recover the original gate and payload
from one finite register. Neither the age nor the input size is
supplied. A terminal one makes the current width exact.
-/
namespace Rule30.PortWrite.Gate

def back (v : Bits) (width : Nat) := decode (suffix v 9) width 14

def unpack (v : Bits) : Nat → Nat × Bits
  | 0 => (0,v)
  | n+1 =>
    let prev := back v (n+1)
    if prev 0 then
      let rest := unpack (suffix prev 7) n
      (rest.1+1,rest.2)
    else (0,v)

variable {v : Bits} {m n : Nat}

theorem decode_frame (h : limit v m) (r s t : Bool) (le : m+1≤n) :
    back (frame r s t v) n = pad v := by
  have a : limit (pad v) n := fun i hi => pad_limit h i (by omega)
  rw [back,incoming,a.restored]

theorem decode_saved (h : limit v m) (le : m+7≤n) :
    back (next v) n=saved v := by
  have a : limit (saved v) n := fun i hi => saved_limit h i (by omega)
  rw [back,closed,a.restored]

theorem complete (h : limit v m) (r s t : Bool) (k : Nat) (le : m+10+16*k≤n) :
    unpack (record (frame r s t v) k) n=(k,frame r s t v) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show record (frame r s t v) 0=frame r s t v by rfl,unpack]
      simp only [decode_frame h r s t (by omega : m+1≤n+1),pad,Bool.false_eq_true,if_false]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have d := decode_saved (bounded (frame_limit h r s t) k)
        (show m+10+16*k+7≤n+1 by omega)
      rw [advance,unpack]
      simp only [d,(contents _).1,(contents _).2,if_true,ih (n:=n) (by omega)]

theorem last (h : limit v (m+1)) (e : v m=true) (r s t : Bool) :
    frame r s t v (m+10)=true := by
  have keep (k : Nat) : coast (pad v) k (m+1)=true := by
    induction k with
    | zero => exact e
    | succ k ih =>
      rw [coast,flow,ih,(pad_limit h).coasting k _ (by omega),
        (pad_limit h).coasting k _ (by omega)]
      rfl
  rw [frame,input,if_neg (by omega),show m+10-9=m+1 by omega,keep]

theorem snapshot (h : limit v (m+1)) (e : v m=true) (r s t : Bool) (k : Nat) :
    let x := record (frame r s t v) k
    let width := m+11+16*k
    limit x width ∧ x (width-1)=true ∧
      (unpack x width).1=k ∧ (unpack x width).2=frame r s t v ∧
      suffix (back (unpack x width).2 width) 1=v := by
  have l : limit (frame r s t v) (m+10+1) := frame_limit h r s t
  dsimp only
  rw [complete h r s t k (by omega),show m+11+16*k-1=16*k+(m+10) by omega]
  refine ⟨bounded l _,grows l (last h e _ _ _) _,rfl,rfl,?_⟩
  dsimp only
  rw [decode_frame h _ _ _ (by omega)]
  funext i
  rw [suffix,Nat.add_comm,pad]

end Rule30.PortWrite.Gate
