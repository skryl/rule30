import Rule30.DoubleRelayBobbinTrackSwitchbackForkEdit

/-! A third stored label makes a complete round with no physical
question and no emitted pulse. One live input can choose this detour,
so the difference between alternative waits can grow without bound. -/
namespace Rule30.TrackChime.Switchback.Fork.Skip
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def route : TagRelay.Sixteen.Switch.Program :=
  [.spin 1,.key true,.spin 9,.wide false]
def rotation : TagRelay.Sixteen.Switch.Program :=
  [.spin 14,.key false,.spin 14]
def routeTo (i : Nibble) : Nibble := if i=0 then 9 else if i=3 then 3 else 0
def spin (i : Nibble) : Nibble := if i=0 then 3 else if i=3 then 9 else 0

def Inlet (i : Nibble) := i=0 ∨ i=3 ∨ i=6
def Held (i : Nibble) := i=0 ∨ i=3 ∨ i=9

def routed (y : Row) := Bridge.drive route y
def twisted (y : Row) := Bridge.drive rotation y

theorem enter (v : Inlet i) :
    i≠5 ∧ Held (routeTo i) ∧ Bridge.station route i=routeTo i := by
  rcases v with rfl|rfl|rfl <;> unfold Held <;> decide +kernel

theorem moves (v : Held i) :
    i≠5 ∧ Held (spin i) ∧ Bridge.station rotation i=spin i ∧ spin (spin (spin i))=i := by
  rcases v with rfl|rfl|rfl <;> unfold Held <;> decide +kernel

theorem release (a : Ready x (routed y) i) (v : Inlet i) :
    Ready (run x 23043) y (routeTo i) ∧ Clip x 23043 (fun _=>False) := by
  have f : Frame 17 x 23043 i := by
    rw [routed,Bridge.drive,Cross.issue,show Bridge.gap route=1804 by rfl] at a
    exact Beacon.Long.standard a (by decide) (by decide) (by decide) (by decide)
  have p := Bridge.send route a
  rw [show Bridge.date route=23043 by rfl,(enter v).2.2] at p
  exact ⟨p,(single f).rename (fun _ _=>by simp [(enter v).1])⟩

theorem rotate (a : Ready x (twisted y) i) (v : Held i) :
    Ready (run x 22147) y (spin i) ∧ Clip x 22147 (fun _=>False) := by
  have f : Frame 17 x 22147 i := by
    rw [twisted,Bridge.drive,Cross.issue,show Bridge.gap rotation=1735 by rfl] at a
    exact Beacon.Long.standard a (by decide) (by decide) (by decide) (by decide)
  have p := Bridge.send rotation a
  rw [show Bridge.date rotation=22147 by rfl,(moves v).2.2.1] at p
  exact ⟨p,(single f).rename (fun _ _=>by simp [(moves v).1])⟩

theorem dormant (a : Ready x (body y) 9) :
    Ready (run x 124199) y 6 ∧ Clip x 124199 (fun _=>False) := by
  unfold body at a
  have e := applied a
  rw [show act .prepare 9=14 by decide +kernel] at e
  have f := applied e
  rw [show act .first 14=10 by decide +kernel] at f
  have g := applied f
  rw [show act .swap 10=9 by decide +kernel] at g
  have h := applied g
  rw [show act .second 9=8 by decide +kernel] at h
  have k := ForwardLoom.B75.Diagonal.quiet (j:=11) h ForwardLoom.B75.Diagonal.bypass8
  have m := applied k
  rw [show act .save 11=6 by decide +kernel] at m
  simp only [←run_add] at m
  refine ⟨m,?_⟩
  have u := (single (frame a)).append ((single (frame e)).append
    ((single (frame f)).append ((single (frame g)).append
    ((single (gateFrame h)).append (single (frame k))))))
  apply u.rename
  intro _ _
  simp [glue]

end Rule30.TrackChime.Switchback.Fork.Skip
