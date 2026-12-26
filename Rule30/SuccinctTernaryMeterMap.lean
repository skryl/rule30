import Rule30.SuccinctTernaryMeterGate
import Rule30.SuccinctBalanceCheckSubstitute

/-!
Insert four records for each digit without expanding any repeated
subword. The first two tapes supply (x,1,0,0), the third (0,z,0,0).
At an absent digit even the constant one is absent. There is no
synchronization requirement on widths or repetition boundaries.
-/
namespace Rule30.Succinct.Ternary.Meter.Cycle
open Charge.Check.Compact (flatSize)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500

def line (late x : Bool) := if late then [false,x,false,false] else [x,true,false,false]

def spread (late : Bool) : Word → Word
  | .lit v => .lit (v.flatMap (line late))
  | .join u v => .join (spread late u) (spread late v)
  | .copies n v => .copies n (spread late v)

def norm (w : Word) (j : Nat) := decide (j<w.width)

def data (u v w : Word) := streams (spread false u) (spread false v) (spread true w)

def code (u v w : Word) := encode (spread false u) (spread false v) (spread true w)

theorem length (b : Bool) : ∀x,(line b x).length=4 := by cases b <;> intro x <;> rfl

theorem linear (b : Bool) (w : Word) : (spread b w).code.length≤12*w.code.length := by
  induction w with
  | lit v =>
    have g := Charge.Check.Compact.names (v.flatMap (line b))
    rw [flatSize _ 4 (length b)] at g
    rw [spread]
    conv => rhs; rw [Word.code,List.length_cons,List.length_cons,List.length_append]
    omega
  | join u v a d =>
    simp only [spread,Word.code,List.length_cons,List.length_append]
    omega
  | copies n v h =>
    simp only [spread,Word.code,List.length_cons,List.length_append]
    omega

theorem size (u v w : Word) : (code u v w).length≤12*(encode u v w).length := by
  rw [code,Ternary.cost,Ternary.cost]
  have a := linear false u
  have b := linear false v
  have c := linear true w
  omega

theorem shape (b : Bool) (w : Word) : (spread b w).width=4*w.width := by
  induction w with
  | lit v => rw [spread,Word.width,Word.width,flatSize _ 4 (length b)]
  | join u v a d => rw [spread,Word.width,Word.width,a,d,Nat.mul_add]
  | copies n v h => rw [spread,Word.width,Word.width,h,Nat.mul_left_comm]

theorem expand (b : Bool) (w : Word) : (spread b w).expand=w.expand.flatMap (line b) := by
  induction w with
  | lit v => rfl
  | join u v a d => rw [spread,Word.expand,Word.expand,a,d,List.flatMap_append]
  | copies n v h =>
    rw [spread,Word.expand,Word.expand,h]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,List.replicate_succ,List.flatten_cons,
        List.flatMap_append,ih]

theorem find (b : Bool) (w : List Bool) (j t : Nat) (h : t<4) :
    (w.flatMap (line b))[4*j+t]?=
      (w[j]?).bind (fun x => (line b x)[t]?) := by
  induction w generalizing j with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rwa [length])]
      rfl
    | succ j =>
      rw [List.getElem?_append_right (by rw [length];omega),length,
        show 4*(j+1)+t-4=4*j+t by omega,ih]
      rfl

theorem bit (b : Bool) (w : Word) (j t : Nat) (l : t<4) :
    (spread b w).bit (4*j+t)=
      (if b then (if t=1 then w.bit j else false)
       else if t=0 then w.bit j else if t=1 then norm w j else false) := by
  rw [Word.bit,Word.exact_lookup,expand,find _ _ _ _ l]
  have e : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  by_cases h : j<w.width
  · rw [List.getElem?_eq_getElem (by rwa [Word.length])]
    rcases e with h'|h'|h'|h' <;> subst t <;> cases b <;> simp [line,norm,h,Word.in_range w j h]
  rw [List.getElem?_eq_none (by rw [Word.length];omega),Word.outside _ _ (by omega)]
  simp [norm,h]

theorem available (w : Word) (j : Nat) (h : w.bit j=true) : norm w j=true := by
  by_cases a : j<w.width
  · simp [norm,a]
  rw [Word.outside _ _ (by omega)] at h
  contradiction

theorem layout (u v w : Word) (j : Nat) :
    data u v w (4*j)=triple (u.bit j) (v.bit j) false ∧
    data u v w (4*j+1)=triple (norm u j) (norm v j) (w.bit j) ∧
    data u v w (4*j+2)=triple false false false ∧
    data u v w (4*j+3)=triple false false false := by
  have z (b : Bool) (w : Word) := bit b w j 0 (by decide)
  simp only [Nat.add_zero] at z
  simp only [data,streams,z,bit _ _ j 1 (by decide),bit _ _ j 2 (by decide),bit _ _ j 3 (by decide)]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.Succinct.Ternary.Meter.Cycle
