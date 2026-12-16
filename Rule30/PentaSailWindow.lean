import Rule30.PentaSailBounds

/-! Embed one paired westward search into each Reed appointment.
The resulting date again carries all scanner state. -/
namespace Rule30.Penta.Sail
set_option Elab.async false

def stamp (t : Nat) := floor t + t
def elapsed (p : CTS.Program) (t j a : Nat) := t+H p t*(4*j+a)
def window (p : CTS.Program) (t j a : Nat) := floor t+elapsed p t j a
def exponent (u : Nat) := (u.log2-20)/3
def date (u : Nat) := u/2^(2*exponent u+20)
def clock (p : CTS.Program) (u : Nat) := (u-stamp (date u))/H p (date u)
def index (p : CTS.Program) (u : Nat) := clock p u / 4
def part (p : CTS.Program) (u : Nat) := clock p u % 4

theorem entry (p : CTS.Program) (t : Nat) : window p t 0 0=stamp t := by
  simp [window,elapsed,stamp]

theorem budget (p : CTS.Program) {t j a : Nat} (v : j≤64*H p t) (l : a≤3) :
    elapsed p t j a < block t := by
  obtain ⟨b,d,_⟩ := binary t
  have x := limit p t
  have z : H p t≤32*size t := by omega
  have y : 4*j+a≤8195*size t := by omega
  have u := Nat.mul_le_mul z y
  rw [Nat.mul_mul_mul_comm] at u
  have g : size t≤size t*size t := Nat.le_mul_of_pos_left _ b
  rw [elapsed,space];omega

theorem recover_exp {t d : Nat} (l : d<block t) :
    exponent (floor t+d)=t.log2 := by
  by_cases x : t=0
  · subst t
    rw [floor,Nat.mul_zero,Nat.zero_add,exponent,Nat.log2_zero]
    by_cases z : d=0
    · rw [z,Nat.log2_zero]
    rw [block,Nat.log2_zero] at l
    have r : d.log2<20 := (Nat.log2_lt z).mpr l
    omega
  let u := floor t+d
  let k := 3*t.log2+20
  have b : 0<block t := Nat.two_pow_pos _
  have e : block t*size t=2^k := by
    rw [block,size,←Nat.pow_add,show 2*t.log2+20+t.log2=k by unfold k;omega]
  have a := Nat.mul_le_mul_left (block t) ((binary t).2.2 x)
  rw [e] at a
  have f : 2^k≤u := Nat.le_trans a (Nat.le_add_right ..)
  have g : u≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) f)
  have c := Nat.mul_le_mul_left (block t) (show t+1≤size t*2 by
    have := (binary t).2.1;omega)
  rw [Nat.mul_succ,←Nat.mul_assoc (block t),e,←Nat.pow_succ] at c
  have h : u<2^(k+1) := by unfold u floor;omega
  have r := (Nat.le_log2 g).mpr f
  have s := (Nat.log2_lt g).mpr h
  rw [exponent]
  change (u.log2-20)/3=t.log2
  unfold k at r s
  omega

theorem recover {t d : Nat} (l : d<block t) :
    date (floor t+d)=t := by
  rw [date,recover_exp l,←block,floor,Nat.mul_add_div (m:=block t) (Nat.two_pow_pos _),
    Nat.div_eq_of_lt l,Nat.add_zero]

theorem fields (p : CTS.Program) {t j a : Nat} (v : j≤64*H p t) (l : a≤3) :
    date (window p t j a)=t ∧ index p (window p t j a)=j ∧ part p (window p t j a)=a := by
  have z : date (window p t j a)=t := recover (budget p v l)
  have g : clock p (window p t j a)=4*j+a := by
    rw [clock,z,window,elapsed,stamp,←Nat.add_assoc,Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (positive p t)]
  rw [index,part,g]
  exact ⟨z,by omega,by omega⟩

theorem recover_first (p : CTS.Program) (t : Nat) : date (stamp t)=t := by
  rw [←entry p t]
  exact (fields _ (by omega) (by decide)).1

theorem ordered (p : CTS.Program) {t j a u : Nat}
    (v : j≤64*H p t) (l : a≤3) (h : t<u) : window p t j a<stamp u := by
  have e : t.log2≤u.log2 := by
    by_cases z : t=0
    · rw [z,Nat.log2_zero];omega
    exact (Nat.le_log2 (show u≠0 by omega)).mpr
      (Nat.le_trans (Nat.log2_self_le z) (by omega))
  have m : block t≤block u := Nat.pow_le_pow_right (by decide) (by omega)
  have y := Nat.mul_le_mul m (show t+1≤u from h)
  rw [Nat.mul_succ] at y
  rw [window,stamp,floor,floor]
  have := budget p v l
  omega

end Rule30.Penta.Sail
