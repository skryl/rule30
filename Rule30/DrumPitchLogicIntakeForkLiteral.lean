import Rule30.DrumPitchLogicIntakeForkWire

/-! One high seed, with either initial phase, obeys a literal
affine receive law and chooses a different infinite route for each
phase. No changes are made during ordinary execution. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def Law (x : Row) (P : Nat) (a : Bool) (i : Nat) :=
  Observed x i ∧
  (Relay.input x i=true ↔ ∃n,date P a n=i) ∧
  (Relay.input x i=true ↔ i=0 ∨ ∃j k,k<9 ∧ Relay.data x j k=true ∧ i=P+9*j+k) ∧
  ∀w n,i=date P w (n+1) → Carries x (date P w n) (digit (phaseAt w n)) i

variable (P : Nat) (p : Delay.Schedule) (a : Bool) (tail : Row)

theorem law (i : Nat) (h : Through p P i) : Law (row p a tail) P a i := by
  refine ⟨observed p a tail i,?_,receiveLaw p a tail h,?_⟩
  · rw [(pins p a tail i).1]
    exact high a h
  intro w n e
  subst i
  exact transfer p a tail w h

/-- The commands and all but one initial cell are common to both
phase assignments. Both root destinations have the specified lamp
control, including the one that would ordinarily be dark. -/
theorem literal :
    ∃x : Row,(∀i,2533≤i → x i=tail i) ∧
      ∀a,let y := EdgeTrain.put x 15 a
        Relay.phaseAt y 0=a ∧ ∀i,Law y P a i := by
  let p := schedule P
  refine ⟨row p false tail,(source p).exterior false true tail,?_⟩
  intro a
  dsimp only
  rw [put]
  exact ⟨(starts p a tail).2,fun i => law P p a tail i (fun _ _ => rfl)⟩

/-- Each preselected horizon admits a common ultimately periodic
west, with all addressed returns through that horizon. -/
theorem finite (N : Nat) :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,2533≤i → x i=tail i) ∧
      ∀a,let y := EdgeTrain.put x 15 a
        Relay.phaseAt y 0=a ∧ ∀i,i≤N → Law y P a i := by
  let p := capped P N
  refine ⟨row p false tail,periodic p false tail (N+1) 1 (by decide) (cap_cycle P N),
    (source p).exterior false true tail,?_⟩
  intro a
  dsimp only
  rw [put]
  exact ⟨(starts p a tail).2,fun i h => law P p a tail i ((cap_agrees P N).prefix h)⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
