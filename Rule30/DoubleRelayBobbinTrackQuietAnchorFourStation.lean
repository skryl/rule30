import Rule30.DoubleRelayBobbinTrackQuietAnchorFourClock

/-! Fixed site, fixed reader program and common capture tick for
all four inputs at each width. Even the entire strict west at
the instant of capture is identical. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Rotor.Front.Pair.Compass.Queue.Station
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false


def raw (n : Nat) (a b : Bool) := Station.data (input n a b) (span n)
def installed (n : Nat) (a b : Bool) := Station.install (input n a b) (span n) (contact n)
def site (n : Nat) := start (contact n)+(contact n : Int)
def verdict (n : Nat) (a b : Bool) := decide (a=true ∧ b=polarity n)

def code (n : Nat) : Encoding :=
  Watched.Control.FeedRail.encoding
    (fun _ => (probe (contact n)).origin [])
    (fun _ => (probe (contact n)).length [])
    (fun w => (probe (contact n)).control [] (Station.data w (span n)))
    (fun w => Station.data w (span n))

variable (n : Nat) (a b : Bool)
local notation "T" => contact n
local notation "Z" => installed n a b
local notation "D" => verdict n a b

theorem prepared : (code n).row (input n a b)=Z := by
  have z := Watched.Control.Motion.Vault.Ray.Probe.encoded
    (fun _ => probe T) (fun _ => []) (fun w => Station.data w (span n)) (input n a b) rfl
  exact z.trans ((probe T).begins (a:=[]) (x:=raw n a b) rfl)

theorem shared (u v : Bool) (i : Int) (h : i<site n) :
    run Z T i=run (installed n u v) T i :=
  neutral T (raw n a b) (raw n u v) i h

theorem sample : run Z T (site n)= !D := by
  rw [installed,site,Station.contact]
  have e := capture n a b
  unfold verdict
  cases h : ray (board (input n a b)) (span n+1) T
  · rw [decide_eq_true (e.mp h)]
    rfl
  rw [decide_eq_false (fun t => Bool.false_ne_true ((e.mpr t).symm.trans h))]
  rfl

private theorem reversed {k : Nat} (h : k%2=1) (u : Nat) (v : Bool)
    (e : run (armed k u) k (start k+↑k)= !v) : Report (armed k u) (due k) v := by
  have z := guarded k u
  rw [Station.response h,e,Bool.not_not] at z
  exact z

theorem report : Report Z (due T) D :=
  reversed (odd n) (raw n a b) D (sample n a b)

theorem alarm : Watched.alarm.eventually Z ↔ a=true ∧ b=polarity n := by
  have u := report n a b
  by_cases h : a=true ∧ b=polarity n
  · rw [verdict,decide_eq_true h] at u
    exact ⟨fun _ => h,fun _ => ⟨_,u.1⟩⟩
  rw [verdict,decide_eq_false h] at u
  exact ⟨fun e => (u e).elim,fun e => (h e).elim⟩

theorem correct :
    Watched.alarm.eventually ((code n).row (input n a b)) ↔
      Halts CTS.next CTS.halted (CTS.initial source (input n a b)) := by
  rw [prepared,alarm]
  exact (terminal n _ _ _).symm

theorem independent :
    Watched.alarm.eventually (installed n a (b ^^ polarity n)) ↔ a=true ∧ b=false := by
  rw [alarm]
  cases polarity n <;> cases b <;> simp

private theorem later {k : Nat} (h : k%2=1) (x : Nat) :
    Watched.alarm.eventually (run (armed k x) k) ↔ run (armed k x) k (start k+↑k)=false := by
  have e := guarded k x
  rw [Station.response h] at e
  cases u : run (armed k x) k (start k+↑k) <;> rw [u] at e
  · refine ⟨fun _ => rfl,fun _ => ⟨due k-k,?_⟩⟩
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (Rotor.Front.Pair.Compass.Queue.Station.late k))]
    exact e.1
  constructor
  · rintro ⟨t,g⟩
    exact False.elim (e ⟨k+t,by rwa [run_add]⟩)
  intro z
  contradiction

def edited : Row := fun i => if i=site n then !run Z T i else run Z T i

theorem causal : Watched.alarm.eventually (edited n a b) ↔ ¬Watched.alarm.eventually Z := by
  have d : edited n a b=run (armed T (raw n a b ^^^ 1)) T :=
    funext (fun i => (change T (raw n a b) i).symm)
  have x : run (armed T (raw n a b)) T (start T+↑T)= !D := sample n a b
  rw [d,later (odd n),change,if_pos rfl,x,Bool.not_not,alarm]
  simp [verdict]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
