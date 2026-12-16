import Rule30.PentaTwin
import Rule30.PentaTempoShape

/-! A closed schedule of binary command dates. The table and the
chosen initial capacity determine the dates. Branches and initial
counter contents do not occur in the formula. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Program state)
variable {Q : Type} [DecidableEq Q] {p : Program Q}

def mark (a : Symbol Q) := decide (a=alarm)
abbrev Timing (p : Program Q) := Tempo.Shape (controller p) mark

def bits (d : Timing p) (s : Two.Config Q) (h : Nat) :=
  Binary.input (d.tape (input p s h))

def edgeTime (d : Timing p) (h n : Nat) := 10*d.F*h+d.A*h*(4^n-1)
def date (d : Timing p) (h n : Nat) := 10*d.F*h+d.A*h*(2*4^n-1)-7

theorem plain_date (d : Timing p) (h n : Nat) :
    edgeTime d h n+d.A*(4^n*h)-7=date d h n := by
  have f : 0<(4:Nat)^n := Nat.pow_pos (by decide)
  have g : d.A*(4^n*h)=d.A*h*4^n := by ac_rfl
  rw [edgeTime,date,g,Nat.add_assoc,←Nat.mul_add,show 4^n-1+4^n=2*4^n-1 by omega]

theorem global_date (d : Timing p) (h n : Nat) :
    edgeTime d h n+d.A*(4^n*h)+d.A*(2*(4^n*h))=edgeTime d h (n+1) := by
  have f : 0<(4:Nat)^n := Nat.pow_pos (by decide)
  have g : d.A*(4^n*h)=d.A*h*4^n := by ac_rfl
  have g' : d.A*(2*(4^n*h))=d.A*h*(2*4^n) := by ac_rfl
  rw [edgeTime,edgeTime,g,g',Nat.add_assoc,Nat.add_assoc,←Nat.mul_add,←Nat.mul_add,Nat.pow_succ]
  congr 2
  omega

theorem date_grows (d : Timing p) {h : Nat} (e : 0<h) (n : Nat) :
    date d h n < date d h (n+1) := by
  have f : 0<(4:Nat)^n := Nat.pow_pos (by decide)
  have k : 7≤d.A*h := by
    have := Nat.mul_le_mul_right h d.positive
    omega
  have inc : d.A*h * (2*4^n - 1 + 1) ≤ d.A*h * (2*4^(n+1) - 1) :=
    Nat.mul_le_mul_left _ (by rw [Nat.pow_succ];omega)
  rw [Nat.mul_succ] at inc
  have before := Nat.mul_le_mul_left (d.A*h) (show 1≤2*4^n-1 by omega)
  rw [Nat.mul_one] at before
  unfold date
  omega

theorem date_bound (d : Timing p) {h : Nat} (e : 0<h) (n : Nat) : n≤date d h n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := date_grows d e n;omega

theorem initial_length (d : Timing p) (s : Two.Config Q) (h : Nat)
    (e : 2^s.x+2^s.y+3≤h) : (bits d s h).length=10*d.F*h := by
  rw [bits,Binary.input,Tempo.encodeLen,d.width,(ready p s h e).width]
  rw [show 10=5*2 by rfl]
  ac_rfl

end Rule30.Penta.Twin
