import Rule30.DoubleRelayBobbinTrackLatchClock

/-! Restart the twenty-bit interval reader without a phase label or
a datum. It may begin at any observed pulse, subtract that pulse's
time, add any origin, and measure time in a power-of-two refinement.
After lock, exactly sixty gaps suffice in the worst case. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Clock
open HiddenTile.Ivy.Fifo (Word)
open TrackClock (accepts hit gap notice)
set_option Elab.async false

def restart (f : Nat → Nat) (r a e : Nat) (i : Nat) := a+2^e*(f (r+i)-f r)

theorem gap_restart (f : Nat → Nat) (p : ∀j,f j<f (j+1)) (r a e i : Nat) :
    gap (restart f r a e) i=2^e*gap f (r+i) := by
  have g : f r≤f (r+i) := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => rw [←Nat.add_assoc];exact Nat.le_trans ih (Nat.le_of_lt (p _))
  rw [gap,restart,restart,Nat.add_sub_add_left,←Nat.mul_sub,←Nat.add_assoc,gap]
  exact congrArg (2^e*·) (by omega)

theorem restarted (f : Nat → Nat) (p : ∀j,f j<f (j+1)) (r a e i : Nat) :
    hit (restart f r a e) i ↔ hit f (r+i) := by
  simp only [hit,gap_restart f p,TrackClock.scaled,Nat.add_assoc]

variable {P v : Word} {H : Prop}

theorem timing (h : Emitter P v H) (launch : Bool) (r a e : Nat) :
    (∃k,notice (restart (trace P v launch) r a e) k=true) ↔ H := by
  rw [TrackClock.window]
  simp only [TrackClock.reports,restarted _ (rising P v launch)]
  constructor
  · rintro ⟨_,b⟩
    exact sound h b
  intro x
  obtain ⟨j,u⟩ := (permanent h).mpr x
  exact ⟨j+39*r,by rw [show r+(j+39*r)=j+40*r by omega,u,Nat.mul_mod_right]⟩

theorem locked (h : Emitter P v H) (x : H) :
    ∃j,∀ (launch : Bool) (r a e k : Nat),j≤r →
      (notice (restart (trace P v launch) r a e) k=true ↔
        20≤k ∧ (r-j+(k-20))%40=0) := by
  obtain ⟨j,u⟩ := (permanent h).mpr x
  refine ⟨j,?_⟩
  intro launch r a e k l
  rw [TrackClock.firing]
  simp only [restarted _ (rising P v launch)]
  constructor
  · rintro ⟨i,rfl,y⟩
    rw [show r+i=j+(r-j+i) by omega,u] at y
    exact ⟨by omega,by simpa only [Nat.add_sub_cancel] using y⟩
  rintro ⟨d,y⟩
  exact ⟨k-20,by omega,by rw [show r+(k-20)=j+(r-j+(k-20)) by omega,u];exact y⟩

theorem sharp (h : Emitter P v H) (x : H) :
    ∃j,∀ (launch : Bool) (a e : Nat),
      (∀r,j≤r → ∃k,k<60 ∧ notice (restart (trace P v launch) r a e) k=true) ∧
      (∀k,k<59 → notice (restart (trace P v launch) (j+1) a e) k=false) := by
  obtain ⟨j,b⟩ := locked h x
  refine ⟨j,fun launch a e => ⟨?_,?_⟩⟩
  · intro r l
    let t := r-j
    refine ⟨20+((t+39)/40*40-t),by omega,?_⟩
    rw [b launch r a e _ l]
    change 20≤20+((t+39)/40*40-t) ∧ (t+(20+((t+39)/40*40-t)-20))%40=0
    omega
  intro k l
  apply Bool.eq_false_iff.mpr
  rw [Ne,b launch (j+1) a e k (by omega)]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Clock
