import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestDigit

/-!
Every finite slice of the same infinite tower takes all assignments
in each sufficiently late block of four-tick samples. The order of
higher digits is not assumed to be standard binary arithmetic.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
set_option maxRecDepth 6000
set_option maxHeartbeats 2800000

variable {x : Row} {p q i j t : Nat} {r : Int} {b : Bool}

theorem Digit.cycles (d : Digit x p) : Clock.Returns x d.site d.tick (p+p) := by
  have h := d.prior.times 2
  rw [Nat.mul_two] at h
  have a : ray x (d.tick+(p+p)) d.site=ray x d.tick d.site := by
    rw [←Nat.add_assoc,d.flip _ (by omega),d.flip _ (by omega),Bool.not_not]
  rw [←Int.sub_add_cancel d.site 1] at a ⊢
  exact h.extend a

theorem Digit.outside (d : Digit x p) (h : Clock.Returns x r t p) : r<d.site := by
  apply Int.lt_of_not_ge
  intro z
  let s := max d.tick t
  have a := d.flip s (Nat.le_max_left ..)
  rw [h.later (show t≤s by exact Nat.le_max_right ..) d.site (by omega)] at a
  simp at a

theorem Digit.before (d : Digit x p) (e : Digit x q) (m : p+p∣q) : d.site<e.site := by
  obtain ⟨n,rfl⟩ := m
  exact e.outside (d.cycles.times n)

theorem halfNext (i : Nat) : half (i+1)=half i+half i := by
  rw [half,half,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem successive (l : i<j) : half i+half i∣half j := by
  rw [←halfNext]
  exact Nat.mul_dvd_mul_left 4 (Nat.pow_dvd_pow 2 l)

noncomputable def Fan.bit (h : Fan x t false b) (s i : Nat) := ray x s (h.digit i).site

theorem Fan.ordered (h : Fan x t false b) (l : i<j) :
    (h.digit i).site<(h.digit j).site := (h.digit i).before (h.digit j) (successive l)

theorem Fan.intact (h : Fan x t false b) (l : i<j) (s : Nat) (a : (h.digit i).tick≤s) :
    h.bit (s+half j) i=h.bit s i := by
  obtain ⟨m,e⟩ := successive l
  rw [e]
  exact ((h.digit i).cycles.later a).times m _ (Int.le_refl _)

theorem Fan.allWords (h : Fan x t false b) (n s : Nat) (l : ∀i,i<n → (h.digit i).tick≤s)
    (w : Nat → Bool) : ∃k,k<2^n ∧ ∀i,i<n → h.bit (s+4*k) i=w i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i e=>by omega⟩
  | succ n ih =>
    obtain ⟨k,a,f⟩ := ih (fun i e=>l i (by omega))
    by_cases e : h.bit (s+4*k) n=w n
    · refine ⟨k,by rw [Nat.pow_succ];omega,?_⟩
      intro i z
      by_cases eq : i=n
      · rw [eq];exact e
      exact f i (by omega)
    refine ⟨k+2^n,by rw [Nat.pow_succ];omega,?_⟩
    intro i z
    rw [Nat.mul_add,←Nat.add_assoc]
    have v := l i z
    by_cases eq : i=n
    · subst i
      have g : h.bit (s+4*k+4*2^n) n=(!h.bit (s+4*k) n) := (h.digit n).flip _ (by omega)
      rw [g]
      exact (by decide : ∀a b:Bool,a≠b → (!a)=b) _ _ e
    exact (h.intact (show i<n by omega) _ (by omega)).trans (f i (by omega))

theorem Fan.readyAll (h : Fan x t false b) (n : Nat) :
    ∃u,∀s,u≤s → ∀w:Nat → Bool,∃k,k<2^n ∧ ∀i,i<n → h.bit (s+4*k) i=w i := by
  have e (m : Nat) : ∃v,∀i,i<m → (h.digit i).tick≤v := by
    induction m with
    | zero => exact ⟨0,fun i l=>by omega⟩
    | succ m ih =>
      obtain ⟨v,z⟩ := ih
      refine ⟨max v (h.digit m).tick,?_⟩
      intro i l
      by_cases eq : i=m
      · rw [eq];exact Nat.le_max_right ..
      exact Nat.le_trans (z i (by omega)) (Nat.le_max_left ..)
  obtain ⟨v,z⟩ := e n
  exact ⟨v,fun s a=>h.allWords n s (fun i l=>Nat.le_trans (z i l) a)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
