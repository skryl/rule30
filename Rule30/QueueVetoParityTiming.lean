import Rule30.QueueVetoParityPhase

/-! The reservation does not use the activation tick or the
generated suffix. Its only varying time input is the initial
Binary age. Stride uses the literal first input label and
the number of one bits in the remaining data. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)

def coefficient (j : Nat) (b : Bool) :=
  let d := 1+2*b.toNat
  if (1+2^j*d)%13=0 then d+4 else d

def depth (n : Nat) := finish n+finish n+8
def reserve (n : Nat) := 2^depth n

variable (w : Word) (b : Bool)

def entry := age 0 (input w b)
def stride := 1+2^cursor w*coefficient (cursor w) b
def date := reserve w.length-entry w b

theorem smallEntry : 0<entry w b ∧ entry w b≤5*2^finish w.length := by
  have g := (Queue.Binary.bounds (input w b)).2
  rw [lengthInput,Nat.pow_succ] at g
  have h : 2^count w.length≤2^finish w.length :=
    Nat.pow_le_pow_right (by decide) (by unfold finish;omega)
  rw [entry,age,Nat.pow_zero,Nat.one_mul]
  omega

theorem residue : entry w b%4=3 := by
  rw [entry,age,Nat.pow_zero,Nat.one_mul,input,body,Bool.toNat_false]
  omega

theorem positive : 0<stride w b := by unfold stride;omega

theorem clear13 : stride w b%13≠0 := by
  have := dyadic (cursor w)
  cases b <;> simp only [stride,coefficient,Bool.toNat_true,Bool.toNat_false] <;> split <;> omega

theorem nonzero (k : Nat) : stride w b*2^k%13≠0 := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.mul_one];exact clear13 w b
  | succ k ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

theorem step : stride w b%4=1 := by
  have h : 2≤cursor w := by unfold cursor count;omega
  obtain ⟨u,e⟩ := Nat.pow_dvd_pow 2 h
  rw [stride,e,Nat.mul_assoc]
  omega

theorem smallStride : stride w b≤8*2^finish w.length := by
  have p := Nat.two_pow_pos (cursor w)
  have g : 2^cursor w≤2^finish w.length :=
    Nat.pow_le_pow_right (by decide) (by have := small w;omega)
  cases b <;> simp only [stride,coefficient,Bool.toNat_true,Bool.toNat_false] <;> split <;> omega

theorem bound : entry w b+stride w b*(10*2^finish w.length)<reserve w.length := by
  let m := 2^finish w.length
  have u : m≤m*m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have e : entry w b≤5*m := (smallEntry ..).2
  have g : stride w b*(10*m)≤80*(m*m) := by
    rw [show 80=8*10 from rfl,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul_right _ (smallStride w b)
  have h : reserve w.length=m*m*256 := by rw [reserve,depth,Nat.pow_add,Nat.pow_add]
  have p : 0<m := Nat.two_pow_pos _
  rw [h]
  change entry w b+stride w b*(10*m)<m*m*256
  omega

theorem appointment : entry w b+date w b=reserve w.length := by
  have := bound w b
  exact Nat.add_sub_of_le (by omega)

theorem before : date w b<reserve w.length := by
  have := appointment w b
  have := (smallEntry w b).1
  omega

theorem byDate : stride w b*(10*2^finish w.length)<date w b := by
  have := appointment w b
  have := bound w b
  omega

theorem timesFour : ∃ u,coefficient (cursor w) b*entry w b=3+2*b.toNat+4*u := by
  have r := residue w b
  refine ⟨(coefficient (cursor w) b*entry w b-3-2*b.toNat)/4,?_⟩
  cases b <;> simp only [coefficient,Bool.toNat_true,Bool.toNat_false] <;> split <;> omega

private theorem shapeAux {j d e f c : Nat} {z : Bool}
    (h : j+2≤f) (a : e+d=2^f) (p : ∃ t,c*e=3+2*z.toNat+4*t) :
    Shape j ((1+2^j*c)*e+d) z := by
  obtain ⟨u,g⟩ := Nat.pow_dvd_pow 2 h
  obtain ⟨t,r⟩ := p
  have v : e+d=2^j*(4*u) := by rw [a,g,Nat.pow_add,Nat.mul_assoc]
  refine ⟨u+t,?_⟩
  rw [Nat.add_mul,Nat.one_mul,Nat.add_right_comm,v,Nat.mul_assoc _ c,r,←Nat.mul_add]
  congr 1
  omega

theorem captureShape :
    Shape (cursor w) (stride w b*entry w b+date w b) b :=
  shapeAux (f:=depth w.length) (by have := small w;unfold depth;omega)
    (appointment w b) (timesFour w b)

end Rule30.QueueVeto.Parity
