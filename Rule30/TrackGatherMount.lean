import Rule30.TrackGatherWindow

/-! The panel, aperture time and site work at the original base
stride, determined by the number of stored letters alone. -/
namespace Rule30.TrackGather
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start period
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 50000
open TrackSync (Good payload table size index address pin start duration)

open TrackReturn (Batch floorTime jump depth)
open TrackSync (origin period message words)

open Queue.Flare.Focus (orderOf)
open Queue.Flare.Focus.Path (elapsed state)
open TrackSync (mountedHeader initial)
open Solo.Gate (entry port)
variable {h : Nat} (v : Batch h) (b : Bool) (m n : Nat)

def capture (h m : Nat) := period h*wait h m
def earlyAt := period h*event v b

theorem power : (board v b).P=2^orderOf (message (v.word false)) :=
  by rw [board,TrackSingleton.period,panel,TrackSingleton.period,rail,origin,Queue.Flare.Focus.power]

theorem speed : (board v b).P=period h := by
  rw [power,←Queue.Flare.Focus.power]
  exact (v.allowed false).base

def computer := Landing.clock (board v b) (pin h) (capture h m) n _ (power v b)

theorem recorded :
    let c := computer v b m n
    c.table (message (v.word false)).length c.x=message (v.word false) := by
  dsimp only
  rw [computer,mountedHeader,board,Queue.Flare.Focus.agedTable,panel,Queue.Flare.Focus.agedTable]
  rw [rail,origin,Queue.Flare.Focus.read]

theorem stored : (computer v b m n).Loaded table := by
  have r := recorded v b m n
  dsimp only at r
  rw [message,List.length_append] at r
  rw [Clock.Loaded,←initial _ _ _ (v.word false).length,r,List.take_left]

theorem earlier (i : Nat) (l : i≤index h) :
    let c := computer v b m n
    let s := state table (Weave.input (v.word b)) i
    let t := elapsed table (Weave.input (v.word b)) i
    c.State s t ∧ c.parse (c.row t) (3*i) s.tape=true ∧
      ∃r,0<r ∧ (∀u,c.RawMove (Queue.Fast.shape table) (c.row t) u ↔ u=r) ∧
      t+r=elapsed table (Weave.input (v.word b)) (i+1) ∧ c.State (CTS.next s) (t+r) :=
  Queue.Flare.Focus.Path.move (stored v b m n) rfl ((v.allowed b).commands i l)

theorem mounted : (computer v b m n).P=period h := by
  have same (c : Clock) (i t r : Nat) (f : c.P=2^r) : (Landing.clock c i t n r f).P=c.P := rfl
  rw [computer,same,speed]

theorem placed : (computer v b m n).tap (pin h)+↑(capture h m)=port (capture h m) n := by
  rw [computer,Landing.address,Solo.Gate.entry,Int.sub_add_cancel]

theorem sample (d : Nat) {a : Bool} (g :
    (board v b).row d ((board v b).tap (pin h))=a) :
    let c := computer v b m n
    run c.x (period h*d) (c.tap (pin h)+↑(period h*d))=a := by
  rw [Clock.row,Ruler.frame,speed] at g
  dsimp only
  rw [computer,Landing.sampled _ _ _ _ _ _ (Nat.le_refl _)]
  exact g

theorem commonLow :
    (computer v b m n).x ((computer v b m n).tap (pin h))=false := by
  have g := sample v b m n 0 (initially v b)
  dsimp only at g
  rw [Nat.mul_zero,Int.natCast_zero,Int.add_zero,run] at g
  exact g

theorem source : run (computer v b m n).x (earlyAt v b)
    ((computer v b m n).tap (pin h)+↑(earlyAt v b))=b :=
  sample _ _ _ _ _ (observed v b)

theorem late : run (computer v b m n).x (capture h m) (port (capture h m) n)=b := by
  rw [←placed v b m n]
  exact sample _ _ _ _ _ (repeatAfter v b m)

end Rule30.TrackGather
