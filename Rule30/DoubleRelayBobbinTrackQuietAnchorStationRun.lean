import Rule30.DoubleRelayBobbinTrackQuietAnchorStationMark

/-! On the installed board the online receiver reaches exactly the
same state at every earlier opening, including every earlier command
in both spans. The eventual fixed alarm is its selected report. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Watched (alarm)
open Watched.Control.Motion.Vault (Ray.walk)
open Rotor.Front.Pair.Compass.Queue.Station
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (k n : Nat)
local notation "X" => board w
local notation "Y" => view w k n

theorem fill_same (j r u : Nat) (l : arrival p w j+u≤k) :
    fill p Y r (prepared p w j) u=hands p w.length X (arrival p w j+u) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [fill,ih (by omega),Nat.add_succ,hands]
    change advance _ _ _ (ray Y (arrival p w j+u)
      (Anchor.command p w.length X (arrival p w j+u) r))=_
    rw [taps w k n _ _ (by omega),reads]
    rfl

theorem jump_same (j r : Nat) (l : arrival p w (j+1)≤k) :
    jump p Y r (prepared p w j)=prepared p w (j+1) := by
  have b := Nat.add_sub_of_le (step p w j)
  rw [jump,show (prepared p w j).s.extent=arrival p w (j+1) from rfl,
    show (prepared p w j).count=arrival p w j from rfl,
    fill_same p w k n j r _ (by rwa [b]),b]
  rfl

theorem received (loss : Nat → Nat) {j : Nat} (l : horizon p w j≤k) :
    receiver p w.length Y loss j=prepared p w (2*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [horizon,Nat.mul_succ] at l
    have a := Nat.le_trans (step p w (2*j+1)) l
    have b := Nat.le_trans (step p w (2*j)) a
    rw [receiver,ih b,jump_same _ _ _ _ _ _ a,jump_same _ _ _ _ _ _ l,Nat.mul_succ]

theorem raw (loss : Nat → Nat) {j : Nat} (l : horizon p w j≤k) :
    observe p w.length Y loss j=pulse p w.length X j (slot loss j) := by
  rw [observe,received p w k n loss l]
  change ray Y (horizon p w j+1) _=_
  rw [taps w k n _ _ (Nat.add_le_add_right l 1)]
  rfl

theorem verdict (loss : Nat → Nat) (j : Nat) :
    let r := slot loss j
    let a := horizon p w j
    let t := atTick p w j r
    Watched.alarm.eventually (put p w j r) ↔
      observe p w.length (view w a t) loss j=true := by
  dsimp only
  rw [raw p w _ _ loss (Nat.le_refl _),sees]

theorem earlier (loss : Nat → Nat) {i j : Nat} (l : i≤j) :
    let r := slot loss j
    let a := horizon p w j
    let t := atTick p w j r
    let z := view w a t
    receiver p w.length z loss i=receiver p w.length X loss i ∧
      observe p w.length z loss i=observe p w.length X loss i ∧
      date p w.length z i (slot loss i)<t := by
  have e : horizon p w i≤horizon p w j ∧
      date p w.length X i (slot loss i)≤date p w.length X j (slot loss j) := by
    induction j with
    | zero =>
      obtain rfl : i=0 := by omega
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le l with rfl|b
      · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
      obtain ⟨a,d⟩ := ih (Nat.le_of_lt_succ b)
      exact ⟨Nat.le_trans a (Anchor.next p w j),Nat.le_trans d
        (Nat.le_of_lt (chronological p w loss j))⟩
  dsimp only
  rw [received p w _ _ _ e.1,online,raw p w _ _ _ e.1,observed,
      (preserved w _ _ p e.1 _).2.1]
  exact ⟨rfl,rfl,Nat.lt_of_le_of_lt e.2 (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station
