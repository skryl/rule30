import Rule30.TrackPairReadResult

/-! Consecutive clock slots of a candidate. Each word is revisited
arbitrarily late by adding zeros before its initial delimiter. All
parameters of the schedule are independent of the input. -/
namespace Rule30.TrackPairRead.Serial
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000

def proposal : Word → Word
  | [] => []
  | false::w => proposal w
  | true::w => w

theorem short (z : Word) : (proposal z).length≤z.length := by
  induction z with
  | nil => exact Nat.zero_le _
  | cons b z ih => cases b <;> simp only [proposal,List.length_cons] <;> omega

theorem returns (h : Word) (n : Nat) :
    proposal (List.replicate n false ++ true::h)=h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,proposal,ih]

def mark : Word → Nat
  | [] => 1
  | b::z => 2*mark z+b.toNat

def unpack : Nat → Nat → Word
  | 0,_ => []
  | n+1,x => decide (x%2=1)::unpack n (x/2)

theorem decode (z : Word) : unpack z.length (mark z)=z := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    rw [List.length_cons,unpack,mark,show (2*mark z+b.toNat)/2=mark z by cases b <;> simp <;> omega,ih]
    congr 1
    cases b <;> simp <;> omega

theorem markSize (z : Word) : 2^z.length≤mark z ∧ mark z+1≤2^(z.length+1) := by
  induction z with
  | nil => decide
  | cons b z ih =>
    rw [List.length_cons,mark,Nat.pow_succ 2 (z.length+1),Nat.pow_succ 2 z.length]
    rw [Nat.pow_succ] at ih
    cases b <;> simp <;> omega

def scale (q : Panel) := 16*(q.P+1)
def width (q : Panel) (n : Nat) := scale q*height n
def base (q : Panel) (z : Word) := width q z.length*mark z
def capacity (q : Panel) (z : Word) := size q (3*(proposal z).length)
def slot (q : Panel) (z : Word) (i : Nat) := base q z+i

def label (q : Panel) (e : Nat) : Word :=
  let n := (e/scale q).log2/4
  unpack n (e/width q n)

variable {q : Panel} {z v : Word} {i j e : Nat}

theorem room (q : Panel) (z : Word) :
    0<capacity q z ∧ capacity q z<width q z.length ∧ width q z.length≤base q z := by
  have p : 0<q.P := q.e.positive q.i
  have g := Nat.two_pow_pos (3*z.length)
  have h := Nat.two_pow_pos (3*(proposal z).length)
  have l := Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.mul_le_mul_left 3 (short z))
  have d := Nat.mul_le_mul_left q.P l
  have b := Nat.mul_pos p h
  refine ⟨?_,?_,Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (markSize z).1)⟩
  · unfold capacity size
    rw [Nat.pow_add,←Nat.mul_assoc q.P]
    omega
  unfold capacity size width scale height
  rw [Nat.pow_add 2 _ 2,←Nat.mul_assoc q.P,Nat.mul_assoc 16,Nat.add_mul,Nat.one_mul]
  omega

theorem valid (a : i<capacity q z) : label q (slot q z i)=z := by
  obtain ⟨_,u,v⟩ := room q z
  have l := Nat.lt_trans a u
  have s : 0<scale q := by unfold scale;omega
  have lo : scale q*2^(4*z.length)≤slot q z i := by
    rw [show 4*z.length=3*z.length+z.length by omega,Nat.pow_add,←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left (width q z.length) (markSize z).1) (Nat.le_add_right ..)
  have hi : slot q z i<scale q*2^(4*z.length+1) := by
    rw [show 4*z.length+1=3*z.length+(z.length+1) by omega,Nat.pow_add,←Nat.mul_assoc]
    have g := Nat.mul_le_mul_left (width q z.length) (markSize z).2
    rw [Nat.mul_succ] at g
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l (base q z)) g
  have m : (slot q z i/scale q).log2=4*z.length := by
    have x := (Nat.le_div_iff_mul_le s).mpr (show 2^(4*z.length)*scale q≤slot q z i by
      rw [Nat.mul_comm];exact lo)
    have y := (Nat.div_lt_iff_lt_mul s).mpr (show slot q z i<2^(4*z.length+1)*scale q by
      rw [Nat.mul_comm];exact hi)
    have r : slot q z i/scale q≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) x)
    have p := (Nat.le_log2 r).mpr x
    have t := (Nat.log2_lt r).mpr y
    omega
  have f : slot q z i/width q z.length=mark z := by
    rw [slot,base,Nat.mul_add_div (by omega),Nat.div_eq_of_lt l,Nat.add_zero]
  simp only [label,m,Nat.mul_div_cancel_left _ (by decide : 0<4),f,decode]

theorem separate (a : i<capacity q z) (b : j<capacity q v)
    (g : slot q z i=slot q v j) : z=v ∧ i=j := by
  have h : z=v := (valid a).symm.trans ((congrArg (label q) g).trans (valid b))
  subst v
  exact ⟨rfl,Nat.add_left_cancel g⟩

theorem inside (a : i<capacity q z) (b : j<capacity q v)
    (l : base q z≤slot q v j) (r : slot q v j≤slot q z i) : z=v ∧ j≤i := by
  have k : slot q v j-base q z≤i := by unfold slot at *;omega
  have g : slot q z (slot q v j-base q z)=slot q v j := Nat.add_sub_of_le l
  obtain ⟨t,u⟩ := separate (Nat.lt_of_le_of_lt k a) b g
  exact ⟨t,by omega⟩

end Rule30.TrackPairRead.Serial
