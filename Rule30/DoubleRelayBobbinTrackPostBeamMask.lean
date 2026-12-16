import Rule30.DoubleRelayBobbinTrackPostBeamPath
import Rule30.DoubleRelayBobbinTrackPostBeamGate

/-! A masked head reader on an ordinary literal orbit. Its interventions
are addressed by the original physical head dates and sites, which
depend on the command history. The later quiet windows do not. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Beam
open HiddenTile.Ivy.Fifo (Word)
open Penta.Observer (row bit headDate headSite)
open Penta.Path (rank depth quantum slot)
set_option Elab.async false
set_option maxHeartbeats 1200000

variable (c p : CTS.Program) (w : Word) (select : Nat → Bool)

def mask : Mask := fun t a =>
  (List.range (t+1)).any fun i =>
    decide (select i=true ∧ headDate c p w i=t ∧ headSite c p w i=a)

def experiment := trial (row c w) (mask c p w select)

theorem lower (i : Nat) : i≤headDate c p w i := by
  have u := radius c w i
  have a : 2≤slot p w i := by unfold slot;omega
  have b := Nat.mul_le_mul_left (quantum c w i) a
  rw [Penta.Path.emission];omega

theorem chooses (t : Nat) (a : Int) : mask c p w select t a=true ↔
    ∃i,select i=true ∧ headDate c p w i=t ∧ headSite c p w i=a := by
  simp only [mask,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,h⟩;exact ⟨i,h⟩
  rintro ⟨i,s,u,v⟩
  exact ⟨i,by have := lower c p w i;omega,s,u,v⟩

theorem clear_run (low : ∀i,select i=true → bit c p w i=false) :
    experiment c p w select=run (row c w) := by
  apply undisturbed
  intro t a h
  obtain ⟨i,g,rfl,rfl⟩ := (chooses c p w select ..).mp h
  exact low i g

variable {i j : Nat}

theorem depth_lt (u : depth c w i<depth c w j) : i<j := by
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · exact h
  · omega
  have := Penta.Path.deeper c w h
  omega

/-- The first high by command index, independent of all future
appointments and the state of the lower rays on the disturbed run. -/
theorem ripple (s : select i=true) (u : bit c p w i=true)
    (first : ∀j,j<i → select j=true → bit c p w j=false)
    {T : Nat} (l : headDate c p w i≤T) :
    Rightmost (experiment c p w select T) (run (row c w) T)
      ((T:Int)-↑(depth c w i)) := by
  have atSite := aperture c p w i
  refine persists (T:=T) (t:=headDate c p w i) ?_ ?_ ?_ ?_ l (Nat.le_refl _)
  · exact (chooses c p w select ..).mpr ⟨i,s,rfl,atSite⟩
  · rwa [←atSite]
  · intro v _ a e h
    obtain ⟨j,b,rfl,rfl⟩ := (chooses c p w select ..).mp h
    rw [aperture] at e
    exact first j (depth_lt c w (by omega)) b
  intro v gt _
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,_,rfl,f⟩ := (chooses c p w select ..).mp h
  rw [aperture] at f
  rcases Nat.lt_trichotomy i j with a|rfl|a
  · have := Penta.Path.deeper c w a;omega
  · omega
  have := Penta.Path.deeper c w a;omega

theorem scale (l : i≤j) : quantum c w i≤quantum c w j := by
  apply Nat.pow_le_pow_right (by decide)
  unfold Penta.Path.exponent rank
  omega

theorem count (l : i≤j) : budget p w i≤budget p w j := by
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_right (Retry.Sparse.largest p) l
  omega

theorem after_rank (l : j≤i) (d : Nat) {k : Nat} (v : budget p w i≤k) :
    headDate c p w j<date (quantum c w i) d k false := by
  have g := Nat.mul_le_mul_right (2^width (quantum c w j) d*k) (scale c w l)
  have h : 2^width (quantum c w j) d≤2^width (quantum c w i) d := by
    apply Nat.pow_le_pow_right (by decide)
    have := scale c w l
    unfold width;omega
  have u := Nat.mul_le_mul_left (quantum c w i) (Nat.mul_le_mul_right k h)
  have z := later c p w j (Nat.le_trans (count p w l) v) d false
  simp only [date,base,Bool.toNat_false,Nat.mul_zero,period,Nat.mul_assoc] at z ⊢
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Beam
