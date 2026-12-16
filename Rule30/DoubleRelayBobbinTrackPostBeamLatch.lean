import Rule30.DoubleRelayBobbinTrackPostBeamMask

/-! The observer's retry windows are independent of all head dates.
No further clearing takes place during a window. One genuinely high
head, once suppressed, forces every later window to register. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Beam
open HiddenTile.Ivy.Fifo (Word)
open Penta.Observer (row bit headDate headSite)
open Penta.Path (rank depth quantum slot)
set_option Elab.async false
set_option maxHeartbeats 1200000

variable (c p : CTS.Program) (w : Word) (select : Nat → Bool)
variable {i j d k : Nat}

theorem divisible (l : i<j) :
    8*quantum c w i ∣ headDate c p w j - 1 := by
  rw [Penta.Path.emission,Nat.add_sub_cancel]
  apply Nat.dvd_mul_right_of_dvd
  rw [quantum,quantum,show 8=2^3 by decide,←Nat.pow_add]
  exact Nat.pow_dvd_pow 2 (by unfold Penta.Path.exponent rank;omega)

theorem aligned (q d k : Nat) :
    8*q ∣ date q d k false - 1 := by
  simp only [date,base,Bool.toNat_false,Nat.mul_zero,Nat.zero_add,Nat.add_sub_cancel_left]
  apply Nat.dvd_mul_right_of_dvd
  rw [Nat.mul_comm 8,period,show 8=2^3 by decide]
  exact Nat.mul_dvd_mul_left q (Nat.pow_dvd_pow 2 (by unfold width;omega))

theorem pause (length : d≤6*quantum c w i) (enough : budget p w i≤k) :
    Pause (mask c p w select) (quantum c w i) d k := by
  intro v pos hi a
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,_,e,_⟩ := (chooses c p w select ..).mp h
  by_cases l : j≤i
  · have := after_rank c p w l d enough
    omega
  have u := divisible c p w (show i<j by omega)
  have g := aligned (quantum c w i) d k
  have y : 0<date (quantum c w i) d k false := by unfold date base;omega
  rw [e,show date (quantum c w i) d k false+v-1 =
      date (quantum c w i) d k false-1+v by omega] at u
  have b := Nat.le_of_dvd pos ((Nat.dvd_add_iff_right g).mpr u)
  unfold wait at hi
  omega

theorem first_high {f : Nat → Bool} (h : ∃i,f i=true) :
    ∃i,f i=true ∧ ∀j,j<i → f j=false := by
  obtain ⟨i,h⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : ∃j,j<i ∧ f j=true
    · obtain ⟨j,e,g⟩ := l
      exact ih j e g
    exact ⟨i,h,fun j e => Bool.eq_false_iff.mpr (fun z => l ⟨j,e,z⟩)⟩

theorem latched (h : ∃i,select i=true ∧ bit c p w i=true) :
    ∃i,∀j,j≥i → ∀d k,d≤6*quantum c w j → budget p w j≤k →
      detected (experiment c p w select) (quantum c w j) d k := by
  have u : ∃i,(select i && bit c p w i)=true := by simpa using h
  obtain ⟨i,a,low⟩ := first_high (f:=fun i => select i && bit c p w i) u
  obtain ⟨sel,high⟩ := Bool.and_eq_true _ _ |>.mp a
  have e : ∀j,j<i → select j=true → bit c p w j=false := by
    intro j l t
    simpa [t] using low j l
  refine ⟨i,?_⟩
  intro j l d k size enough
  have z := ripple c p w select sel high e (Nat.le_of_lt (after_rank c p w l d enough))
  have g := radius c w i
  have pwr := scale c w l
  apply (pause c p w select size enough).equiv _ |>.mpr
  exact activate (edge c w) (returns c w j) (by omega) (by omega) (by omega) k
    (Nat.le_refl _) z

theorem sound (h : detected (experiment c p w select) (quantum c w i) d k) :
    ∃j,select j=true ∧ bit c p w j=true := by
  apply Classical.byContradiction
  intro e
  rw [clear_run c p w select (fun j g => Bool.eq_false_iff.mpr (fun z => e ⟨j,g,z⟩))] at h
  have z := quiet_base (edge c w) (returns c w i) (by have := minimum c w i;omega) d k
  rw [heard,Nat.sub_zero] at z
  exact z h

end Rule30.DoubleRelay.Bobbin.Track.Post.Beam
