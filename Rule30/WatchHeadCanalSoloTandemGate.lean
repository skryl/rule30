import Rule30.WatchHeadCanalSoloTandemWindow

/-! A fixed 78-cell receiver. The first input controls whether a
packet launches. The next cell chooses between two launch dates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Fast (Clock)
open TrackBeacon (Word queue tip)
open Triple (ray flip adjacent)
open TrackSingleton (age rank place scale unit adjust pointer goal elapsed tick epoch)
open TrackSync (Good payload index words size)
set_option maxHeartbeats 350000

def rack : Edge.Rack := ⟨57,0x4923bbb97f0ea9c7f2a⟩
def patch (b c : Bool) := join 1 79 (rack.word b) c.toNat
def contact (x : Row) (j : Int) (b c : Bool) := Prefix x j 80 (patch b c)
def lap (c : Bool) := if c then 8 else 7
def lengths (c : Bool) :=
  if c then [74,68,64,60,55,50,42,35] else [74,67,61,54,50,42,35]

variable {x : Row} {j : Int} {b c : Bool}

theorem code (h : contact x j b c) :
    Retry.Ready x j false ∧ x (j+78)=b ∧ x (j+79)=c := by
  exact ⟨h.shorten (by decide) (by cases b <;> cases c <;> decide +kernel),
    (h.packet 78 (by decide)).symm.trans (by cases b <;> cases c <;> decide +kernel),
    (h.packet 79 (by decide)).symm.trans (by cases b <;> cases c <;> decide +kernel)⟩

theorem accepted (h : contact x j false c) :
    Retry.Ready (run x (11*lap c)) (j+↑(lap c)) true := by
  have u := Choice.walk h (show Choice.path 80 (patch false c) (lengths c)
    35 (Retry.slot true)=true by cases c <;> decide +kernel)
  rw [show (lengths c).length=lap c by cases c <;> rfl] at u
  exact u

theorem prior (h : contact x j false true) : Prefix (run x 77) (j+7) 32 A :=
  Choice.walk h (show Choice.path 80 (patch false true)
    [74,68,64,60,55,50,42] 32 A=true by decide +kernel)

theorem ignored (h : contact x j false true) : ¬Retry.Ready (run x 77) (j+7) true := by
  intro g
  have p := ((prior h).packet 31 (by decide)).trans (g.packet 31 (by decide)).symm
  exact (by decide +kernel : (A.testBit 31)≠(Retry.slot true).testBit 31) p

theorem locked (h : contact x j true c) : Present (run x 66) (j+6) true := by
  have a : Prefix x j 79 (rack.word true) :=
    h.shorten (by decide) (by cases c <;> decide +kernel)
  have e := Choice.walk a (show Choice.path 79 (rack.word true)
    [75,69,61,56,52,47] 32 closed=true by decide +kernel)
  exact ⟨e.west,e.packet⟩

theorem silent (h : contact x j true c) (l : 137≤j) : Quiet x j := by
  intro t
  by_cases a : t<66
  · exact h.shield t 0 (by omega)
  have e := Gate.quiet _ _ (by omega : 11≤j+6) (locked h) (t-66)
  rw [←run_add,show 66+(t-66)=t by omega] at e
  rw [e];unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem station (h : contact x j b c) (l : 137≤j) : Alarm x ↔ b=false := by
  cases b
  · exact ⟨fun _ => rfl,fun _ => Retry.later ((accepted h).report (by omega))⟩
  exact ⟨fun u => False.elim (Armed.quiet (silent h l) u),fun u => Bool.noConfusion u⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
