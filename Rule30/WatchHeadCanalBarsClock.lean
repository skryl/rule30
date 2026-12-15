import Rule30.WatchHeadCanalBarsTrials

/-! Install the common-site raw contact. Only the count and
length of the flag word index the precomputed phase table.
The literal bits still determine the full launch rank. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Cable.Duplex (Inlet valid)
open Cable.Oscillator (pin calibrated)
open Pivot (domain)
set_option maxRecDepth 4500

variable (n : Nat) (xs w : Bits)

def tapIndex := addressAt n xs.length (highs xs)+1
def reference := Focus.age (seed program)
  (scale xs.length*alignment n xs.length (highs xs))

theorem schedule : prepared n xs+(trials n xs w).length=K n xs := by
  rw [length];exact fits n xs

def inlet : Inlet where
  K := K n xs
  t := prepared n xs
  ps := trials n xs w
  fits := schedule n xs w
  ref := reference n xs
  address := addressAt n xs.length (highs xs)
  entry := starting n xs w
  order := 28
  power := Tide.period

def pre := (inlet n xs w).physical
def physical := run (pre n xs w) (shift n xs)
def clock := Offset.Advance.clock (inlet n xs w).clock (adjust n xs)
def sample := run (physical n xs w) (contact n xs)
def above := run (inlet n xs w).feed (prepared n xs)

private theorem sameClock (q : Inlet) (d : Nat) :
    (Offset.Advance.clock q.clock d).x=run q.physical (q.clock.P*d) := rfl

theorem actual : (clock n xs w).x=physical n xs w :=
  sameClock (inlet n xs w) (adjust n xs)

theorem rate : (clock n xs w).P=2^28 := Tide.period

theorem loaded : (clock n xs w).Loaded program := by
  apply Offset.Advance.loaded
  apply Inlet.loaded
  exact Focus.agedLoaded (seed program) _ (Focus.literal program)

theorem headRay : (clock n xs w).tap (tapIndex n xs)=
    Cable.Duplex.ray (K n xs)+↑(shift n xs) := by
  have y := (inlet n xs w).selected
  change (inlet n xs w).clock.tap (tapIndex n xs)=Cable.Duplex.ray (K n xs) at y
  rw [clock,Offset.Advance.onRay,y];rfl

theorem location :
    (clock n xs w).tap (tapIndex n xs)+↑(contact n xs)=point n xs.length := by
  rw [headRay,absolute]

theorem sampled : sample n xs w=run (pre n xs w) (prepared n xs) := by
  rw [sample,physical,←run_add,Nat.add_comm,prepared]

theorem synced : calibrated (pre n xs w) (tempo n xs) :=
  (inlet n xs w).calibration

private theorem setup (k t : Nat) (ps : Cable.Duplex.Program)
    (g : t+ps.length=k) (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock)
    (a e r : Nat) (h : q.P=2^r) :
    let v : Inlet := ⟨k,t,ps,g,q,a,e,r,h⟩
    v.physical=Cable.Duplex.install k t ps v.feed := rfl

theorem installedPre : pre n xs w=
    Cable.Duplex.install (K n xs) (prepared n xs) (trials n xs w) (inlet n xs w).feed := by
  rw [pre,inlet]
  exact setup _ _ _ (schedule n xs w) (reference n xs)
    (addressAt n xs.length (highs xs)) (starting n xs w) 28 Tide.period

theorem waiting : Cable.Ferry.Below (sample n xs w)
    (Cable.Duplex.layout (K n xs) (prepared n xs) (trials n xs w)) (point n xs.length) := by
  rw [sampled,installedPre,←installedAt n xs]
  exact Cable.Duplex.lower _ _ _ _

theorem launchRow : sample n xs w=
    Cable.Duplex.launch (K n xs) (prepared n xs) (trials n xs w) (above n xs w) := by
  rw [sampled,installedPre,above]
  exact (Cable.Duplex.installed ..).1

variable (p : domain n w)
include p

theorem initialRank : (clock n xs w).E=launch 0 (input xs w) := offset n xs w p

theorem probe :
    let q := reference n xs
    q.row (starting n xs w+(adjust n xs+epoch n xs)) (q.tap (tapIndex n xs))=valueAt n xs w := by
  rw [←Nat.add_assoc,offset n xs w p]
  exact phaseMap n xs w _

theorem observed : sample n xs w (point n xs.length)=valueAt n xs w := by
  rw [sampled,←installedAt n xs]
  exact ((inlet n xs w).contact (u:=adjust n xs+epoch n xs) (strobe n xs)).trans (probe n xs w p)

theorem held : above n xs w (point n xs.length)=valueAt n xs w := by
  have g := observed n xs w p
  rw [launchRow,Cable.Duplex.launch,Cable.Duplex.board,Cable.Duplex.join,
    installedAt,if_neg (by omega)] at g
  exact g

theorem output : run (pre n xs w) (tempo n xs) (pin (tempo n xs))=
    (valueAt n xs w && valid (trials n xs w)) := by
  have a := waiting n xs w
  rw [←installedAt n xs] at a
  have f := (Cable.Duplex.pass (schedule n xs w) a).2
  rw [installedAt,observed n xs w p,sampled,←run_add,Cable.Duplex.timeline (schedule n xs w)] at f
  exact f

end Rule30.SparseTag.Square.Bars
