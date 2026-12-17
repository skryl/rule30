import Rule30.TrackFlagSlateBlocks

/-! Every large enough side length arising at a power of two
allows every square. No solve or search is required to place the
data in a block with that leading bit. -/
namespace Rule30.TrackFlag.Slate
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (body)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {q b x : Nat}

theorem multiple (d : enabled q b) (h : b=2^b.log2) :
    width b*radix (side b)^side b ∣ b := by
  have y := (balance d).2
  rw [exponent,power,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add]
  have m := Nat.pow_dvd_pow 2 y
  exact Nat.dvd_trans m (show 2^b.log2 ∣ b by rw [←h];exact Nat.dvd_refl _)

theorem place (d : enabled q b) (h : b=2^b.log2)
    (l : x<radix (side b)^side b) :
    ∃a,b≤a ∧ block q a ∧ side a=side b ∧ ticket a=x := by
  let r := radix (side b)^side b
  let a := b+width b*x
  have e := multiple d h
  have t := length b
  have z : width b*r≤b := Nat.le_of_dvd (Nat.pos_of_ne_zero (alive d)) e
  have v := Nat.mul_lt_mul_of_pos_left l t
  have p : b≤a := Nat.le_add_right ..
  have u : a<2^(b.log2+1) := by
    rw [Nat.pow_succ,←h]
    unfold a r at *
    omega
  have y := level (by rw [←h];exact p) u
  have f : side a=side b := by rw [side,order,y];rfl
  have m : width a=width b := congrArg span f
  have w : width b ∣ b := Nat.dvd_trans (Nat.dvd_mul_right _ _) e
  have k : r ∣ b/width b := by
    obtain ⟨i,g⟩ := e
    have j : b=width b*(r*i) := by rw [←Nat.mul_assoc];exact g
    exact ⟨i,(congrArg (·/width b) j).trans (Nat.mul_div_cancel_left _ t)⟩
  refine ⟨a,p,⟨by rw [enabled,y];exact d,?_⟩,f,?_⟩
  · rw [m]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add w (Nat.dvd_mul_right _ _))
  rw [ticket,m,f]
  change (b+width b*x)/width b%r=x
  rw [Nat.add_mul_div_left _ _ t,Nat.add_mod,Nat.mod_eq_zero_of_dvd k,Nat.zero_add,
    Nat.mod_mod,Nat.mod_eq_of_lt l]

theorem tall (q cut bound : Nat) :
    ∃b,cut<b ∧ enabled q b ∧ b=2^b.log2 ∧ bound≤side b := by
  let d := cut+bound+q.log2+1
  let s := 16*2^(2*d)
  let b := 2^s
  have y : b.log2=s := Nat.log2_two_pow
  have a : d<2^d := Nat.lt_two_pow_self
  have k : 2*d<2^(2*d) := Nat.lt_two_pow_self
  have u : s<b := Nat.lt_two_pow_self
  have f : side b=2^d := by
    rw [side,order,y,show s/16=2^(2*d) by unfold s;omega,Nat.log2_two_pow]
    congr 1
    omega
  refine ⟨b,?_,?_,by rw [y],?_⟩
  · unfold s d at *
    omega
  · rw [enabled,y]
    unfold s d at *
    omega
  rw [f]
  unfold d at *
  omega

theorem late (p : CTS.Program) (w : Word) (q cut : Nat)
    (h : Halts CTS.next CTS.halted (CTS.initial p w)) :
    ∃a,cut<a ∧ block q a ∧ ask a=body w ∧ accepts p (side a) (ticket a) := by
  obtain ⟨bound,t⟩ := squares p w h
  obtain ⟨b,l,d,k,u⟩ := tall q cut bound
  obtain ⟨x,g,e,y⟩ := t _ u
  obtain ⟨a,r,z,m,j⟩ := place d k g
  exact ⟨a,by omega,z,by rwa [ask,j,m],by rwa [m,j]⟩

end Rule30.TrackFlag.Slate
