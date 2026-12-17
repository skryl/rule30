import Rule30.TrackFlagSlateScale

/-! Each block is wholly inside one power-of-two interval.
All epochs in a block have exactly the same raw square and hence
the same first-row query. -/
namespace Rule30.TrackFlag.Slate
set_option Elab.async false
set_option maxHeartbeats 2300000

def block (q a : Nat) := enabled q a ∧ a%width a=0

variable {q a e i : Nat}

theorem level {s : Nat} (l : 2^s≤e) (h : e<2^(s+1)) : e.log2=s := by
  have a : e≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) l)
  have y := (Nat.le_log2 a).mpr l
  have z := (Nat.log2_lt a).mpr h
  omega

theorem inside (u : enabled q e) (d : width e ∣ a) (l : a≤e) (h : e<a+width e) :
    2^e.log2≤a ∧ a+width e≤2^(e.log2+1) := by
  have v : width e ∣ 2^e.log2 := by
    rw [exponent]
    exact Nat.pow_dvd_pow _ (by have := (balance u).2;omega)
  have w : width e ∣ 2^(e.log2+1) := by rw [Nat.pow_succ];exact Nat.dvd_mul_right_of_dvd v _
  have y := Nat.log2_self_le (alive u)
  have z := Nat.lt_log2_self (n:=e)
  constructor
  · by_cases m : a<2^e.log2
    · have r := Nat.le_of_dvd (by omega) (Nat.dvd_sub v d)
      omega
    omega
  have r := Nat.le_of_dvd (by omega) (Nat.dvd_sub w d)
  omega

theorem cover (u : enabled q e) : ∃a,block q a ∧ a≤e ∧ e<a+width a := by
  let r := width e
  let a := r*(e/r)
  have l := length e
  have g := Nat.mod_lt e l
  have z : e%r+a=e := Nat.mod_add_div ..
  have h : a≤e := by omega
  have k : e<a+width e := by unfold r at *;omega
  have d : width e ∣ a := Nat.dvd_mul_right _ _
  obtain ⟨y,b⟩ := inside u d h k
  have s : a.log2=e.log2 := level y (by omega)
  have f : width a=width e := by rw [width,side,order,s];rfl
  refine ⟨a,⟨?_,?_⟩,h,by rwa [f]⟩
  · rwa [enabled,s]
  rw [f]
  exact Nat.mod_eq_zero_of_dvd d

theorem stable (g : block q a) (h : i<width a) :
    enabled q (a+i) ∧ side (a+i)=side a ∧ ticket (a+i)=ticket a ∧
      ask (a+i)=ask a ∧ signal (a+i)=wire (side a) (ticket a) i ∧
      (a+i)%width (a+i)=i := by
  have d := Nat.dvd_of_mod_eq_zero g.2
  obtain ⟨y,b⟩ := inside g.1 d (Nat.le_refl _) (by omega)
  have z : (a+i).log2=a.log2 := level (by omega) (by omega)
  have s : side (a+i)=side a := by rw [side,order,z];rfl
  have f : width (a+i)=width a := congrArg span s
  have u : (a+i)%width a=i ∧ (a+i)/width a=a/width a := by
    have k := length a
    have m : a=width a*(a/width a) := by
      have := Nat.mod_add_div a (width a)
      omega
    let r := width a
    have t := Nat.add_mul_div_left i (a/r) (show 0<r from k)
    have l : a+i=i+r*(a/r) := by rw [Nat.add_comm];exact congrArg (i+·) m
    rw [l]
    change _%r=i ∧ _/r=_
    rw [t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.zero_add]
    exact ⟨rfl,rfl⟩
  have r : ticket (a+i)=ticket a := by rw [ticket,s,f,u.2];rfl
  refine ⟨by rw [enabled,z];exact g.1,s,r,?_,?_,by rw [f,u.1]⟩
  · rw [ask,r,s];rfl
  rw [signal,r,s,f,u.1]

end Rule30.TrackFlag.Slate
