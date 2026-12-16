import Rule30.DoubleRelayBobbinTrackPulseGapPins
import Rule30.DoubleRelayBobbinTrackPulseGapIdle

/-! One input cell causes a generated gate, which determines a new
gate after intervening carrier pulses. Editing that second gate changes
the third independently of both the input and the first edit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Carrier
open Plan
set_option Elab.async false

set_option maxHeartbeats 5000000 in
theorem chart : ∀a b c : Bool,
    (incoming 19 (coil a b c 19)).testBit 2=a ∧
    (incoming 56 (coil a b c 56)).testBit 2=b ∧
    (coil a b c 113).testBit 2=(!c) ∧
    (coil a b c 26).testBit 1=(!(a && b)) ∧
    (coil a b c 63).testBit 1=(!(c && (a == b))) ∧
    (coil a b c 119).testBit 1=c := by
  decide +kernel

theorem pins (a b c : Bool) (east : Row) :
    let X := trace a b c east
    step (X 19) 3=a ∧ step (X 56) 3=b ∧ X 113 3=(!c) := by
  intro X
  obtain ⟨l,r,s,_⟩ := chart a b c
  exact ⟨(before a b c east 19 (by decide)).symm.trans l,
    (before a b c east 56 (by decide)).symm.trans r,
    (known a b c east 113 (by decide) 2 (by decide)).symm.trans s⟩

theorem reports (a b c : Bool) (east : Row) :
    let X := trace a b c east
    X 21 2=b ∧ X 58 2=c ∧ X 114 2=(!c) := by
  intro X
  have f : plan.Follows X := follows _ _ _
  have h : plan.Installed (X 0) := installed _ _
  exact ⟨f.pin h (sent 0),f.pin h (sent 1),
    (f.pin h (sent 2)).trans (pins a b c east).2.2⟩

theorem timing (a b c : Bool) (east : Row) :
    let X := trace a b c east
    date X 0=(if a && b then 18 else 26) ∧
    date X 1=(if c && (a == b) then 55 else 63) ∧
    date X 2=(if c then 119 else 111) := by
  intro X
  obtain ⟨_,_,_,l,r,s⟩ := chart a b c
  have L : X 26 2=(!(a && b)) :=
    (known a b c east 26 (by decide) 1 (by decide)).symm.trans l
  have R : X 63 2=(!(c && (a == b))) :=
    (known a b c east 63 (by decide) 1 (by decide)).symm.trans r
  have S : X 119 2=c :=
    (known a b c east 119 (by decide) 1 (by decide)).symm.trans s
  unfold date arrive
  rw [show plan.pair=true by rfl,show probe 0=18 by rfl,
    show probe 1=55 by rfl,show probe 2=111 by rfl]
  simp only [show 18+8=26 by rfl,show 55+8=63 by rfl,show 111+8=119 by rfl,L,R,S]
  cases a <;> cases b <;> cases c <;> decide

theorem unedited (a : Bool) (east : Row) :
    trace a a a east=run (row a east) := by
  obtain ⟨u,v,_⟩ := pins a a a east
  exact unchanged _ _ _ u v

theorem ordinaryPins (a : Bool) (east : Row) :
    let X := run (row a east)
    X 20 3=a ∧ X 57 3=a ∧ X 113 3=(!a) ∧
    X 21 2=a ∧ X 58 2=a ∧ X 114 2=(!a) := by
  intro X
  have z := pins a a a east
  have y := reports a a a east
  rw [unedited] at z y
  exact ⟨z.1,z.2.1,z.2.2,y⟩

theorem ordinaryDates (a : Bool) (east : Row) :
    let X := run (row a east)
    date X 0=(if a then 18 else 26) ∧
    date X 1=(if a then 55 else 63) ∧
    date X 2=(if a then 119 else 111) := by
  have z := timing a a a east
  rw [unedited] at z
  cases a <;> exact z

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Carrier
