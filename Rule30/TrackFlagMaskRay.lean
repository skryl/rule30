import Rule30.TrackFlagMask

/-! The exact all-time trace at a single predetermined site. Each
physical flag is a block of consecutive highs with only zeros before
and afterwards. This needs no state, parser or observation schedule. -/
namespace Rule30.TrackFlag.Mask
open TrackBeacon (Word)
open Schedule (period)
open Rotor.Front.Pair.Compass.Pulse (hold dark)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2100000

def index (q t : Nat) := (t/period q).log2
def first (q j : Nat) := period q*2^j
def site (q t : Nat) := tip (first q (index q t))+↑t

theorem positive (q : Nat) : 0<period q := by unfold period;omega

theorem distance (q j : Nat) : j<first q j :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ (positive q))

theorem double (q j : Nat) : first q (j+1)=2*first q j := by
  rw [first,first,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]

theorem separated (q : Nat) {i j : Nat} (h : i<j) : 2*first q i≤first q j := by
  rw [←double]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem upper (q t : Nat) : t<2*first q (index q t) := by
  rw [←double,first,Nat.mul_comm]
  apply (Nat.div_lt_iff_lt_mul (positive q)).mp
  by_cases z : t/period q=0
  · rw [z]
    exact Nat.two_pow_pos _
  exact (Nat.log2_lt z).mp (Nat.lt_succ_self _)

theorem between (q t j : Nat) (p : 0<j) :
    index q t=j ↔ first q j≤t ∧ t<first q (j+1) := by
  constructor
  · intro h
    have hi := upper q t
    rw [h,←double] at hi
    refine ⟨?_,hi⟩
    have z : t/period q≠0 := by
      intro e
      rw [index,e,Nat.log2_zero] at h
      omega
    rw [first,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (positive q)).mp ((Nat.le_log2 z).mp (Nat.le_of_eq h.symm))
  rintro ⟨a,b⟩
  rcases Nat.lt_trichotomy (index q t) j with l|l|l
  · have := separated q l
    have := upper q t
    omega
  · exact l
  have g : first q (j+1)≤first q (index q t) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)
  have z : t/period q≠0 := by
    intro e
    rw [index,e,Nat.log2_zero] at l
    omega
  have v : first q (index q t)≤t := by
    rw [first,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (positive q)).mp (Nat.log2_self_le z)
  omega

theorem shines (q : Nat) (b : Bool) (u : Word) (j t : Nat) (h : u.length<first q j) :
    run (rig q b (first q j) u).x t (site q t)=true ↔ index q t=j := by
  let a := rig q b (first q j) u
  change frame a.x t (tip (first q (index q t)))=true ↔ _
  have r := upper q t
  rcases Nat.lt_trichotomy (index q t) j with z|z|z
  · have g := separated q z
    have e (i : Int) (l : tip (first q (index q t))≤i)
        (k : i≤tip (first q (index q t))+2*↑t) : a.x i=false :=
      west q b (first q j) u i (by unfold tip at *;omega) (by unfold tip at *;omega)
    rw [hold (fun i l k => e i (Int.le_of_lt l) k),e _ (Int.le_refl _) (by omega)]
    exact iff_of_false Bool.false_ne_true (by omega)
  · rw [z] at r ⊢
    have f := hold (x:=a.x) (t:=t) (j:=tip (first q j)) (fun i l k =>
      east q b (first q j) u i l (by omega))
    exact iff_of_true (f.trans (lamp q b (first q j) u)) rfl
  have e : a.d=2111084+12*first q j+u.length := endAt ..
  have g := separated q z
  have f := (dark a.dark t).2 (tip (first q (index q t))) (by unfold tip;omega)
  rw [f]
  exact iff_of_false Bool.false_ne_true (by omega)

end Rule30.TrackFlag.Mask
