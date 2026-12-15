import Rule30.WatchHeadCanalSquareWire

/-! The same moving ray, period, application time, positions and
phase for every candidate and both forms of all deletions. -/
namespace Rule30.SparseTag.Square.Pivot
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Cable.Duplex (Inlet valid)
open Cable.Oscillator (pin calibrated)
set_option maxRecDepth 4500

def reference (n : Nat) := Focus.age (seed program) (alignment n)

theorem probe (n : Nat) (w : Bits) :
    let q := reference n
    q.row (launch 0 w+age n) (q.tap (address n+1))=signal n w := by
  dsimp only [reference]
  rw [Focus.aged,Focus.location,signal,atPhaseIndex,column]

def K (n : Nat) := time n+count n
def ray (n : Nat) := Cable.Duplex.ray (K n)
def point (n : Nat) := Cable.Duplex.point (K n) (time n)
def tempo (n : Nat) := Cable.Duplex.T (K n)
def missTime (n : Nat) := Cable.Oscillator.delay (tempo n)

variable (n : Nat) (w : Bits)

theorem schedule : time n+(trials n w).length=K n := by rw [fits];rfl

def inlet : Inlet where
  K := K n
  t := time n
  ps := trials n w
  fits := schedule n w
  ref := reference n
  address := address n
  entry := launch 0 w
  order := 28
  power := Tide.period

def clock := (inlet n w).clock
def physical := (inlet n w).physical
def sample := run (physical n w) (time n)
def above := run (inlet n w).feed (time n)

private theorem sameClock (q : Inlet) : q.clock.x=q.physical := rfl

private theorem installedAt (k t : Nat) (ps : Cable.Duplex.Program)
    (g : t+ps.length=k) (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock)
    (a e r : Nat) (h : q.P=2^r) :
    let v : Inlet := ⟨k,t,ps,g,q,a,e,r,h⟩
    v.physical=Cable.Duplex.install k t ps v.feed := rfl

theorem installed : physical n w=Cable.Duplex.install (K n) (time n) (trials n w) (inlet n w).feed := by
  rw [physical,inlet]
  exact installedAt (K n) (time n) (trials n w) (schedule n w) (reference n)
    (address n) (launch 0 w) 28 Tide.period

theorem actual : (clock n w).x=physical n w := sameClock (inlet n w)
theorem synced : calibrated (physical n w) (tempo n) := (inlet n w).calibration
theorem loaded : (clock n w).Loaded program :=
  (inlet n w).loaded (Focus.agedLoaded (seed program) (alignment n) (Focus.literal program))

theorem location : (clock n w).tap (address n+1)+↑(time n)=point n :=
  (inlet n w).location

theorem uniform :
    (clock n w).P=2^28 ∧ (clock n w).tap (address n+1)=ray n :=
  ⟨Tide.period,(inlet n w).selected⟩

theorem contact : sample n w (point n)=signal n w :=
  ((inlet n w).contact (u:=age n) rfl).trans (probe n w)

theorem waiting : Cable.Ferry.Below (sample n w)
    (Cable.Duplex.layout (K n) (time n) (trials n w)) (point n) := by
  rw [sample,installed,point]
  exact Cable.Duplex.lower (K n) (time n) (trials n w) (inlet n w).feed

theorem launchRow : sample n w=
    Cable.Duplex.launch (K n) (time n) (trials n w) (above n w) := by
  rw [sample,installed,above]
  exact (Cable.Duplex.installed (K n) (time n) (trials n w) (inlet n w).feed).1

theorem held : above n w (point n)=signal n w := by
  have g := contact n w
  rw [launchRow,Cable.Duplex.launch,Cable.Duplex.board,Cable.Duplex.join,
    if_neg (by unfold point;omega)] at g
  exact g

theorem output : run (physical n w) (tempo n) (pin (tempo n))=
    (signal n w && valid (trials n w)) := by
  have f := (Cable.Duplex.pass (schedule n w) (waiting n w)).2
  rw [←point,contact,sample,←run_add,Cable.Duplex.timeline (schedule n w)] at f
  exact f

theorem room : Duel.budget (size n)<tempo n := by
  unfold tempo Cable.Duplex.T K count;omega

end Rule30.SparseTag.Square.Pivot
