import Rule30.PentaTollStationPitch

/-! Compiling each logical slot to a fixed string of Toll
programs. The two possible output columns are disjoint, and
neither of them can interfere with entry or report. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.Two.Feedback hiding period
open Chart (Pair)
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

def mode (j h : Nat) : Mode :=
  if h=0 then .entry else if h=1 ∧ u.alert j=true then .report else
    if u.test j h false then .low else if u.test j h true then .high else .quiet

theorem residue (j h : Nat) (q : Bool) (g : u.test j h q=true) : h%5=Pitch.column q := by
  obtain ⟨i,a,_,rfl⟩ := (Pitch.tests u.p u.c (u.label j) q h).mp g
  exact Pitch.aligned ..

theorem busy (j h : Nat) (p : Pair) :
    (u.mode j h).pin p=(decide (h=0) && p.2) := by
  rw [mode]
  split
  next a => simp [a,Mode.pin]
  next a =>
    simp only [a,decide_false,Bool.false_and]
    split
    · rfl
    split
    · rfl
    split <;> rfl

theorem emits (j h : Nat) (p : Pair) :
    (u.mode j h).echo p=(p.2 && u.test j h p.1) := by
  rw [mode]
  split
  next a =>
    have b : u.test j h p.1=false := by
      apply Bool.eq_false_iff.mpr
      intro g
      have q := u.residue _ _ _ g
      cases r : p.1 <;> simp [Pitch.column,a,r] at q
    simp [b,Mode.echo]
  split
  next a =>
    have b : u.test j h p.1=false := by
      apply Bool.eq_false_iff.mpr
      intro g
      have q := u.residue _ _ _ g
      cases r : p.1 <;> simp [Pitch.column,a.1,r] at q
    simp [b,Mode.echo]
  split
  next a =>
    have b : u.test j h true=false := by
      apply Bool.eq_false_iff.mpr
      intro g
      have q := (u.residue _ _ _ a).symm.trans (u.residue _ _ _ g)
      contradiction
    cases r : p.1 <;> simp [Mode.echo,a,b,r]
  next a =>
    split
    next b => cases r : p.1 <;> simp [Mode.echo,a,b,r]
    next b => cases r : p.1 <;> simp [Mode.echo,a,b,r]

theorem alarms (j h : Nat) (p : Pair) :
    (u.mode j h).alarm p=(decide (h=1) && u.alert j && p.2 && !p.1) := by
  rw [mode]
  split
  next a => simp [a,Mode.alarm]
  split
  next a => simp [a.1,a.2,Mode.alarm]
  next a =>
    have e : (decide (h=1) && u.alert j)=false := by
      apply Bool.eq_false_iff.mpr
      simpa using a
    rw [e]
    split
    · rfl
    split <;> rfl

end Rule30.Penta.Toll.Station.Driver
