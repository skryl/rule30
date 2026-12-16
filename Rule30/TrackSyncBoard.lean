import Rule30.TrackSyncStride

/-! The physical input includes an unmodified copy of every
binary letter after the literal raw table. The mount uses the base
period to position the receiver, then its odd dilation to run Queue. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin orderOf)
open Queue.Flare.Focus.Path (elapsed state live)
variable (h : Nat) (w : Word) (n : Nat)

def message := raw table ++ w
def width := (raw table).length+size h
def period := 2^((width h+2-3)+1)
def due := period h*calendar h
def pin := address h+1
def origin := rawOrigin (message w)
def prepared := Queue.Flare.Focus.age (origin w) (factor h w*start w)
theorem preparedPower : (prepared h w).P=2^orderOf (message w) :=
  (TrackSingleton.period (origin w) (factor h w*start w)).trans (Queue.Flare.Focus.power _)
def mount := Landing.clock (prepared h w) (pin h) (due h) n
    (orderOf (message w)) (preparedPower h w)
def computer := stride (mount h w n) (factorOdd h w) (start w)

theorem initial (c : Clock) (x : Row) (i j : Nat) :
    (c.table (i+j) x).take i=c.table i x := by
  apply List.ext_getElem
  · simp [Clock.table]
  intro k hk hg
  rw [List.getElem_take]
  simp only [Clock.table,List.getElem_ofFn]

theorem recorded :
    (mount h w n).table (message w).length (mount h w n).x=message w := by
  rw [mount,mountedHeader,prepared,Queue.Flare.Focus.agedTable]
  exact Queue.Flare.Focus.read _

theorem readable :
    (computer h w n).table (message w).length (computer h w n).x=message w := by
  rw [computer,literal,recorded]

theorem stored : (computer h w n).Loaded table := by
  have r := readable h w n
  rw [message,List.length_append] at r
  rw [Clock.Loaded,←initial _ _ _ w.length,r,List.take_left]

theorem earlier {j : Nat} (l : live table (Weave.input w) (j+1)) :
    let c := computer h w n
    let t := elapsed table (Weave.input w) j
    let s := state table (Weave.input w) j
    c.State s t ∧ c.parse (c.row t) (3*j) s.tape=true ∧
    ∃d,0<d ∧ (∀r,c.RawMove (Queue.Fast.shape table) (c.row t) r ↔ r=d) ∧
      t+d=elapsed table (Weave.input w) (j+1) ∧ c.State (CTS.next s) (t+d) :=
  Queue.Flare.Focus.Path.move (stored h w n) rfl l

variable {h w} {b : Bool}

theorem Good.base (g : Good h w b) : (origin w).P=period h := by
  rw [origin,Queue.Flare.Focus.power,orderOf,message,List.length_append,g.1];rfl

theorem Good.period (g : Good h w b) : (mount h w n).P=TrackSync.period h := by
  have same (c : Clock) (i t r : Nat) (f : c.P=2^r) : (Landing.clock c i t n r f).P=c.P := rfl
  rw [mount,same,preparedPower,←Queue.Flare.Focus.power]
  exact g.base

theorem Good.timeAt (g : Good h w b) :
    (computer h w n).P*duration h w=due h := by
  change (mount h w n).P*factor h w*duration h w=_
  rw [g.period,Nat.mul_assoc,scaled g];rfl

theorem Good.appointment (g : Good h w b) :
    (computer h w n).P*(elapsed table (Weave.input w) (index h)+2^address h)=due h := by
  have f := g.timeAt n
  rw [g.time] at f
  exact f

theorem placed :
    (computer h w n).tap (pin h)+↑(due h)=Solo.Gate.port (due h) n := by
  rw [computer,kept,mount,Landing.address,Solo.Gate.entry,Int.sub_add_cancel]

end Rule30.TrackSync
