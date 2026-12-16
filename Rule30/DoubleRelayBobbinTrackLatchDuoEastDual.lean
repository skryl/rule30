import Rule30.DoubleRelayBobbinTrackLatchDuoEastLinkEcho

/-! A second aperture in the same retry. The rank voltage there
is the complement of the original one. Both apertures preserve the
mod-seven and mod-2^20 clocks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank.Dual
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def multiplier (w : Nat) := 2^(2-w%3)

theorem range (w : Nat) : 1≤multiplier w ∧ multiplier w≤4 := by
  exact ⟨Nat.two_pow_pos _,Nat.pow_le_pow_right (by decide) (by omega : 2-w%3≤2)⟩

theorem residue (w : Nat) : (2*2^w*multiplier w)%7=1 := by
  have z (m : Nat) : (2^(3*m))%7=1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ,Nat.pow_add,show 2^3=8 from rfl];omega
  rw [multiplier,←Nat.pow_one 2,←Nat.pow_add,←Nat.pow_add,
    show 1+w+(2-w%3)=3*(w/3+1) by omega]
  exact z _

variable (P v : Word)

def jump (i d : Nat) := band P v i d*multiplier (width P v i d)-2*stepSize P v i
def later (i d n : Nat) := launch P v i d n+jump P v i d
def here (i d n : Nat) := post P v i d n+↑(jump P v i d)

theorem size (i d : Nat) : width P v i d+8*stepSize P v i<band P v i d := by
  let w := width P v i d
  have v' := radius P v i
  have t : 2+w≤2^w := by
    have b : 2≤w := by unfold w width; omega
    have c := Nat.lt_pow_self (n:=w-1) (by decide : 1<2)
    have a : 2^w=2^(w-1)*2 := by rw [←Nat.pow_succ];congr 1
    omega
  have z := Nat.mul_le_mul_left (stepSize P v i) t
  have y := Nat.le_mul_of_pos_left w (by omega : 0<stepSize P v i)
  rw [Nat.mul_add,Nat.mul_comm _ 2] at z
  rw [band,Nat.mul_assoc]
  unfold w at z y
  unfold width lag at z y ⊢
  omega

theorem bounds (i d : Nat) :
    width P v i d+6*stepSize P v i<jump P v i d ∧ jump P v i d≤4*band P v i d := by
  have u := size P v i d
  have m := range (width P v i d)
  have g := Nat.mul_le_mul_left (band P v i d) m.1
  have l := Nat.mul_le_mul_left (band P v i d) m.2
  rw [jump];omega

theorem jump_eq (i d : Nat) :
    jump P v i d+2*stepSize P v i=band P v i d*multiplier (width P v i d) := by
  have := (bounds P v i d).1
  unfold jump at *
  omega

theorem quotient (i d : Nat) :
    jump P v i d = 2*stepSize P v i *
      (2*2^width P v i d*multiplier (width P v i d)-1) := by
  rw [Nat.mul_sub,Nat.mul_one,jump,band]
  congr 1
  rw [show 4=2*2 from rfl];ac_rfl

theorem mod (i d : Nat) : 7∣jump P v i d := by
  rw [quotient]
  apply Nat.dvd_mul_left_of_dvd
  apply Nat.dvd_of_mod_eq_zero
  have := residue (width P v i d)
  omega

theorem mod7 (i d n : Nat) : later P v i d n%7=tick P v i%7 := by
  rw [later,Nat.add_mod,Nat.mod_eq_zero_of_dvd (mod P v i d),Nat.add_zero,Nat.mod_mod]
  exact East.mod7 P v i _

theorem ordered (i d n : Nat) :
    (endAt P v i d n:Int)<here P v i d n ∧
    ↑(later P v i d n+span P v i d+2)<post P v i d (n+1) := by
  have y := distance P v i d
  have z := bounds P v i d
  have m := size P v i d
  have e : launch P v i d (n+1)=launch P v i d n+7*band P v i d := by
    rw [spacing P v i d (n+1),spacing P v i d n,Nat.mul_succ,Nat.mul_add,
      Nat.mul_comm _ 7, Nat.add_assoc]
  unfold here post anchor later endAt span
  rw [e]
  unfold width lag at m z
  unfold lag
  omega

variable {P v} {H : Prop}

theorem lattice (t : Tuned P) (v : Word) (i d n : Nat) :
    later P v i d n%1048576=1 := by
  have l : 1048576 ∣ jump P v i d := by
    rw [quotient,power v t]
    apply Nat.dvd_mul_right_of_dvd
    apply Nat.dvd_mul_left_of_dvd
    exact Nat.pow_dvd_pow 2 (show 20≤exponent P v i by unfold exponent;omega)
  rw [later,Nat.add_mod,Nat.mod_eq_zero_of_dvd l,Nat.add_zero,Nat.mod_mod]
  exact (residues t v i d n).1

theorem expansion (h : Emitter P v H) (i d n : Nat) :
    ∃r, 0<r ∧ later P v i d n+2*stepSize P v i =
      early P v i+band P v i d*r := by
  obtain ⟨r,m⟩ := age h i (width P v i d) n
  refine ⟨r+multiplier (width P v i d),Nat.add_pos_right _ (range _).1,?_⟩
  rw [later,Nat.add_assoc,jump_eq,Nat.mul_add,←Nat.add_assoc]
  congr 1
  rw [launch,instant,returned,m,Nat.mul_add,Nat.add_right_comm,early,band,stepSize,
    Nat.pow_add 2 (3*i+2),Nat.pow_add 2 (3*i) 2,show 2^2=4 from rfl]
  ac_rfl

theorem reversed (h : Emitter P v H) (i d n : Nat) :
    run (row P v) (later P v i d n) (pin P v i (later P v i d n)) =
      (!samples P v true i) := by
  obtain ⟨r,pos,e⟩ := expansion h i d n
  let a := 2*2^width P v i d*r
  have u : 0<a := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) pos
  have z : (gate P v).P*(2^(3*i+1)*(a+(samples P v true i).toNat-1))+1 =
      later P v i d n := by
    have g : band P v i d*r=2*stepSize P v i*a := by
      unfold band a; rw [show 4=2*2 from rfl];ac_rfl
    rw [g,phase] at e
    rw [←Nat.mul_assoc,Nat.pow_succ,←Nat.mul_assoc,←stepSize,Nat.mul_comm _ 2,
      Nat.mul_sub,Nat.mul_add,Nat.mul_one]
    have gpos : 0<later P v i d n := by have := bounds P v i d; unfold later; omega
    cases b : samples P v true i
    · simp [b] at e ⊢;omega
    simp [b] at e ⊢;omega
  have p := (gate P v).active (3*i+1) (a+(samples P v true i).toNat-1)
  rw [(gate P v).fromSeed,z,Ruler.frame,tap] at p
  rw [row,TrackOrigin.literalRow,pin,
    show (↑(later P v i d n):Int)-↑(offset P v i)= -↑(offset P v i)+↑(later P v i d n) by omega]
  refine p.trans ?_
  have y : a%2=0 := by unfold a;rw [Nat.mul_assoc];omega
  cases samples P v true i
  · exact decide_eq_true (by simp;omega)
  exact decide_eq_false (by simp;omega)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank.Dual
