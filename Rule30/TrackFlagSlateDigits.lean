import Rule30.TrackFlagDuoSmallReader

/-! Each proposed Queue row is an octal integer with one digit
per cell. The fixed checker compares the next row against the tail
of the current row, then a single appendant. Its only storage is a
phase, a bounded appendant remainder and a success bit. -/
namespace Rule30.TrackFlag.Slate
open Rotor.Front.Pair.Compass
open Queue (body)
open Pulse (Word)
open TrackPairRead (rotate)
open TrackPairRead.Wide (longest ruleLength)
set_option Elab.async false
set_option maxHeartbeats 2200000

def radix (n : Nat) := 8^n

theorem room (n : Nat) : 0<radix n := Nat.pow_pos (by decide)

theorem cap (w : Word) : body w<radix w.length := by
  rw [radix,show (8:Nat)=2^3 from rfl,←Nat.pow_mul]
  exact Queue.bounded _

theorem fits {w : Word} {n : Nat} : body w<radix n ↔ w.length≤n := by
  constructor
  · induction w generalizing n with
    | nil => exact fun _ => Nat.zero_le _
    | cons b w ih =>
      cases n with
      | zero => rw [body,show radix 0=1 by rfl];omega
      | succ n =>
        rw [body,radix,Nat.pow_succ,List.length_cons]
        intro h
        exact Nat.succ_le_succ (ih (by rw [radix];omega))
  intro h
  exact Nat.lt_of_lt_of_le (cap w) (Nat.pow_le_pow_right (by decide) h)

structure State (p : CTS.Program) where
  phase : Fin p.size
  left : Fin (radix (longest p))
  ok : Bool

def clean (s : State p) : Prop := s.ok=true ∧ s.left.val=0

instance (s : State p) : Decidable (clean s) := by unfold clean;infer_instance

def init (p : CTS.Program) : State p := ⟨⟨0,p.positive⟩,⟨0,room _⟩,true⟩
def start (s : State p) (head : Nat) : State p :=
  let next := if head=0 then s.phase else rotate (p:=p) s.phase
  let extra := if head=6 then body (p.rules s.phase) else 0
  ⟨next,⟨extra,by
    unfold extra
    split
    · exact fits.mpr (ruleLength p _)
    exact room _⟩,decide (clean s)⟩

def take (s : State p) (a b : Nat) : State p :=
  let expected := if a=0 then s.left.val%8 else a
  let left := if a=0 then s.left.val/8 else s.left.val
  ⟨s.phase,⟨left,by unfold left;split <;> omega⟩,s.ok && decide (b=expected)⟩

def scan : Nat → State p → Nat → Nat → State p
  | 0,s,_,_ => s
  | n+1,s,x,y => scan n (take s (x%8) (y%8)) (x/8) (y/8)

def row (n : Nat) (s : State p) (x y : Nat) : State p :=
  scan n (start s (x%8)) (x/8) y

theorem phase (s : State p) (x y n : Nat) : (scan n s x y).phase=s.phase := by
  induction n generalizing s x y with
  | zero => rfl
  | succ n ih => rw [scan,ih];rfl

theorem digits (s : State p) (w : Word) (y n : Nat)
    (l : w.length≤n) (u : y<radix n) :
    clean (scan n s (body w) y) ↔
      s.ok=true ∧ y=body w+radix w.length*s.left.val := by
  induction n generalizing s w y with
  | zero =>
    have e : w=[] := List.eq_nil_of_length_eq_zero (by omega)
    have d : y=0 := by rw [show radix 0=1 by rfl] at u;omega
    subst w y;rw [scan,clean];simp [body,radix];omega
  | succ n ih =>
    have v : y/8<radix n := by rw [radix,Nat.pow_succ] at u;rw [radix];omega
    cases w with
    | nil =>
      rw [scan,body,show 0/8=0 from rfl]
      have h := ih (take s (0%8) (y%8)) [] (y/8) (by simp) v
      rw [show body []=0 from rfl] at h
      rw [h]
      simp [take,radix]
      rw [and_assoc,and_congr_right_iff];intro;omega
    | cons b w =>
      have a : w.length≤n := by rw [List.length_cons] at l;omega
      have low : body (b::w)%8=4+2*b.toNat := by rw [body];cases b <;> simp <;> omega
      have high : body (b::w)/8=body w := by rw [body];cases b <;> simp <;> omega
      rw [scan,low,high,ih _ w _ a v,body,List.length_cons]
      simp only [take,if_neg (show ¬4+2*b.toNat=0 by omega),Bool.and_eq_true,decide_eq_true_eq,
        radix,Nat.pow_succ,Nat.mul_assoc]
      rw [Nat.mul_left_comm (8^w.length) 8]
      rw [and_assoc,and_congr_right_iff];intro;omega

end Rule30.TrackFlag.Slate
