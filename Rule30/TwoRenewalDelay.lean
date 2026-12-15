import Rule30.TwoRenewalEarly

/-!
For any phases the first missed hit postpones the marker by
exactly lcm(p,q) rounds. The two windows of p*q rounds are fixed
before the first hit is known.
-/
namespace Rule30.Two.Renewal
open Feedback.Five.Latch.Once (pulse)

variable {a b x y i j : Nat}

theorem spacing (h : Joint (due a x) (due b y) i) (l : i≤j) :
    Joint (due a x) (due b y) j ↔ Nat.lcm (a+1) (b+1) ∣ j-i := by
  simp only [Joint,marks] at h ⊢
  obtain ⟨⟨hx,dx⟩,⟨hy,dy⟩⟩ := h
  constructor
  · rintro ⟨⟨_,d⟩,⟨_,e⟩⟩
    refine Nat.lcm_dvd ?_ ?_
    · rw [show j-i=(j-x)-(i-x) by omega]
      exact Nat.dvd_sub d dx
    rw [show j-i=(j-y)-(i-y) by omega]
    exact Nat.dvd_sub e dy
  intro h
  refine ⟨⟨by omega,?_⟩,by omega,?_⟩
  · rw [show j-x=i-x+(j-i) by omega]
    exact Nat.dvd_add dx (Nat.dvd_trans (Nat.dvd_lcm_left _ _) h)
  rw [show j-y=i-y+(j-i) by omega]
  exact Nat.dvd_add dy (Nat.dvd_trans (Nat.dvd_lcm_right _ _) h)

theorem missed (h : First (due a x) (due b y) i) :
    First (edit (due a x) i) (due b y) j ↔ j=i+Nat.lcm (a+1) (b+1) := by
  have p := lcm_positive a b
  have z : First (edit (due a x) i) (due b y) (i+Nat.lcm (a+1) (b+1)) := by
    refine ⟨(absent h _).mpr ⟨(spacing h.1 (by omega)).mpr ?_,by omega⟩,?_⟩
    · rw [Nat.add_sub_cancel_left];exact Nat.dvd_refl _
    intro n l d
    obtain ⟨s,c⟩ := (absent h n).mp d
    have g := Nat.le_of_not_lt (fun u => h.2 n u s)
    have := Nat.le_of_dvd (show 0<n-i by omega) ((spacing h.1 g).mp s)
    omega
  exact ⟨fun t => t.unique z,fun d => d.symm ▸ z⟩

theorem missedY (h : First (due a x) (due b y) i) :
    First (due a x) (edit (due b y) i) j ↔ j=i+Nat.lcm (a+1) (b+1) := by
  have swap (f g : Signal) (n : Nat) : First f g n ↔ First g f n := by
    have s (k : Nat) : Joint f g k ↔ Joint g f k := and_comm
    simp only [First,s]
  rw [swap,missed ((swap _ _ _).mp h),Nat.lcm_comm]

def reserve (a b x y : Nat) := horizon a b x y + (a+1)*(b+1)

theorem room (h : First (due a x) (due b y) i) :
    i+Nat.lcm (a+1) (b+1)<reserve a b x y := by
  have t : i<horizon a b x y := (phased a x).bound (phased b y) h
  have u : Nat.lcm (a+1) (b+1)≤(a+1)*(b+1) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  unfold reserve
  omega

theorem unedited (h : First (due a x) (due b y) i) (t : Nat) :
    pulse (seed (due a x) (due b y) (reserve a b x y)) t ↔ t=onset i := by
  rw [←exact_row,bounded]
  constructor
  · rintro ⟨k,_,e,r⟩
    rw [e,r.unique h];rfl
  exact fun e => ⟨i,by have := room h;omega,e,h⟩

theorem signals (h : First (due a x) (due b y) i) :
    let w := seed (due a x) (due b y) (reserve a b x y)
    run w (52*i) (point i)=true ∧ run w (onset i) (wire i)=true := by
  obtain ⟨u,v⟩ := wires (live (due a x) (due b y) (reserve a b x y))
    (show i<reserve a b x y by have := room h;omega)
  exact ⟨u.trans h.1.1,v.trans h.1.2⟩

theorem delayX (h : First (due a x) (due b y) i) (t : Nat) :
    observed (initialChange (due a x) (due b y) (reserve a b x y) i) i t ↔
      t=52*Nat.lcm (a+1) (b+1)+26 := by
  have u := room h
  rw [branch _ _ (by omega)]
  simp only [missed h,onset]
  constructor
  · rintro ⟨_,_,e,f⟩
    omega
  exact fun e => ⟨_,u,by omega,rfl⟩

theorem delayY (h : First (due a x) (due b y) i) (t : Nat) :
    seen (altered (due a x) (due b y) (reserve a b x y) i) i t ↔
      t=52*Nat.lcm (a+1) (b+1) := by
  have u := room h
  rw [physical _ _ (by omega)]
  simp only [missedY h,onset]
  constructor
  · rintro ⟨_,_,e,f⟩
    omega
  exact fun e => ⟨_,u,by omega,rfl⟩

end Rule30.Two.Renewal
