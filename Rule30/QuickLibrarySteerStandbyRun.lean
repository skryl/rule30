import Rule30.QuickLibrarySteerStandbyFrame

namespace Rule30.Quick.Seven.Library.Steer.Standby
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Indefinite repetition. The receiver's initial row does
not depend on a future sequence of diagnostic deliveries. -/

abbrev Stream := Nat → Request

def state (a : Stream) : Nat → Bool
  | 0 => false
  | n+1 => heard (state a n) (a n)

def visits (x : Row) (a : Stream) : Nat → Row
  | 0 => x
  | n+1 => frame (visits x a n) (a n) 18

def record (x : Row) (a : Stream) (t : Nat) :=
  let n := t/18
  frame (visits x a n) (a n) (t%18) 0

def empty : Stream := fun _ => 0

def install (s : Bool) (upper : Row) : Row := fun i =>
  if i<0 then cell (-1-i).toNat 0 else
  if i<10 then (code s).testBit i.toNat else upper (i-10)

theorem loaded (s : Bool) (upper : Row) : Board (install s upper) s := by
  constructor
  · intro k
    rw [install,if_pos (by omega),show (-1-(-1-(k:Int)):Int).toNat=k by omega]
  intro k l
  rw [install,if_neg (by omega),if_pos (by omega),show (0+↑k:Int).toNat=k by omega]

theorem once (a : Stream) (n : Nat) :
    state a n=true ↔ ∃k<n,(a k).val≠0 := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state,heard,Bool.or_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro (⟨k,l,u⟩|u)
      · exact ⟨k,by omega,u⟩
      exact ⟨n,by omega,u⟩
    rintro ⟨k,l,u⟩
    by_cases z : k=n
    · exact Or.inr (by rwa [←z])
    exact Or.inl ⟨k,by omega,u⟩

variable {x : Row}

theorem Board.repeats (h : Board x false) (a : Stream) (n : Nat) :
    Board (visits x a n) (state a n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next _

theorem Board.site (h : Board x false) (a : Stream) (t : Nat) :
    record x a t=(film (choose (state a (t/18)) (a (t/18)))).testBit (t%18) :=
  (h.repeats a _).read _ _ (by omega)

theorem Board.frameSite (h : Board x false) (a : Stream) (n i : Nat) (l : i<18) :
    record x a (18*n+i)=(film (choose (state a n) (a n))).testBit i := by
  rw [h.site,show (18*n+i)/18=n by omega,show (18*n+i)%18=i by omega]

theorem plain (x : Row) (t : Nat) : record x empty t=run x t 0 := by
  have p (n : Nat) : visits x empty n=run x (18*n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [visits,ih,show empty n=0 by rfl,frame_zero,Nat.mul_succ,run_add]
  rw [record]
  rw [p,show empty (t/18)=0 by rfl,frame_zero,←run_add,Nat.div_add_mod]

end Rule30.Quick.Seven.Library.Steer.Standby
