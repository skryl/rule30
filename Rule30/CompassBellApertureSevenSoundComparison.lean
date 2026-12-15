import Rule30.CompassBellApertureSevenSoundExtend

/-! A general paired installation. The gap conditions involve only
the two initial ranks and the address of the candidate mark. The
same timing and calibration apply to both actual inputs. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Envelope
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open Flare
open Focus.Path renaming state → sourceAt
open Focus.Path (elapsed seed)
open SparseTag (Bits)

structure Pair where
  plan : Plan.Target
  raw : Bool → Bits
  index : Nat
  gap : Nat
  stride : Nat
  copies : Nat
  separates : ignite 0 (raw false)=ignite 0 (raw true)+gap ∨
    ignite 0 (raw true)=ignite 0 (raw false)+gap
  aligned : gap*stride=2^(3*index+1)*copies
  odd : copies%2=1
  before : Couple.Path plan (raw true) index
  marked : plan.marked (sourceAt plan.prog (raw true) index)
  sustained : ∀i,Couple.Path plan (raw false) i

namespace Pair
variable (q : Pair)

def prog := extend q.plan
def rank := ignite (3*q.index) (sourceAt q.plan.prog (q.raw true) q.index).tape
def age := q.rank-ignite 0 (q.raw true)
def reversed := decide (ignite 0 (q.raw false)<ignite 0 (q.raw true))
def pivot := if q.reversed then ignite 0 (q.raw false)+q.age else q.rank
def offset := (seed q.prog).align (3*q.index+1) q.pivot q.gap q.stride q.reversed
def basis := Focus.age (seed q.prog) q.offset
def choice : Shell.Choice where
  ref := q.basis
  k := 3*q.index+1
  order := Focus.orderOf (Fast.raw q.prog)
  power := Focus.power _
def feed (e : Nat) := q.choice.mount e q.age
def mount (b : Bool) := q.feed (ignite 0 (q.raw b))
def clock (b : Bool) := (q.mount b).clock
def physical (b : Bool) := (q.mount b).physical
def time := (seed q.prog).P*q.age
def port := Shell.base q.time 0+33
def radius : Int := ↑(Fast.raw q.prog).length+2

theorem room : Focus.origin q.basis q.radius :=
  ⟨(Focus.room (Fast.raw q.prog)).1,
    fun i l => Focus.blank _ _ (Focus.room (Fast.raw q.prog)) ((seed q.prog).P*q.offset) i l⟩

def paint (e : Nat) := q.choice.strip q.radius q.room e q.age
def strip (w : Bits) := q.paint (ignite 0 w)
def code := Shell.encode q.strip

theorem loaded (b : Bool) : (q.clock b).Loaded q.prog :=
  q.choice.loaded (Focus.agedLoaded _ _ (Focus.literal q.prog)) _ _

theorem encoded (b : Bool) : q.code.row (q.raw b)=q.physical b := Shell.encoded _ _

theorem footprint (w : Bits) : (q.code.data w).length=(q.paint 0).width :=
  Shell.width _ _

theorem arrival : ignite 0 (q.raw true)+q.age=q.rank :=
  (Focus.Path.reaches q.before.live).2

theorem read (b : Bool) :
    q.basis.row (ignite 0 (q.raw b)+q.age) (q.basis.tap (3*q.index+1))=b := by
  have g := (seed q.prog).pair _ q.pivot _ _ _ q.reversed q.aligned q.odd
  change (seed q.prog).row (q.offset+q.pivot) ((seed q.prog).tap (3*q.index+1))=(!q.reversed) ∧
    (seed q.prog).row (q.offset+q.gap+q.pivot) ((seed q.prog).tap (3*q.index+1))=q.reversed at g
  rw [basis,Focus.aged,Focus.location]
  have sep := q.separates
  have a := q.arrival
  by_cases l : ignite 0 (q.raw false)<ignite 0 (q.raw true)
  · have r : q.reversed=true := decide_eq_true l
    rw [pivot,r,if_pos rfl] at g
    cases b
    · exact g.1
    rw [show q.offset+(ignite 0 (q.raw true)+q.age)=
      q.offset+q.gap+(ignite 0 (q.raw false)+q.age) by omega]
    exact g.2
  have r : q.reversed=false := decide_eq_false l
  rw [pivot,r,if_neg (by decide)] at g
  cases b
  · rw [show q.offset+(ignite 0 (q.raw false)+q.age)=q.offset+q.gap+q.rank by omega]
    exact g.2
  rw [q.arrival]
  exact g.1

theorem entered (b : Bool) : Shell.At (q.physical b) q.time 0 b :=
  q.choice.aim (e:=ignite 0 (q.raw b)) (u:=q.age) (q.read b)

theorem signal (b : Bool) :
    (q.clock b).tap (3*q.index+1)+↑q.time=q.port ∧
    run (q.physical b) q.time q.port=b := ⟨(q.mount b).location,(q.entered b).2⟩

theorem common (i : Int) (h : i<q.port) :
    run (q.physical true) q.time i=run (q.physical false) q.time i :=
  q.choice.common _ _ _ _ h

theorem source (b : Bool) :
    Halts CTS.next q.plan.marked (CTS.initial q.plan.prog (q.raw b)) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨i,g⟩ => (q.sustained (i+1) i (by omega)).2 g) (by decide)
  exact iff_of_true ⟨q.index,q.marked⟩ rfl

theorem report (b : Bool) :
    alarmBit.eventually (q.code.row (q.raw b)) ↔
      Halts CTS.next q.plan.marked (CTS.initial q.plan.prog (q.raw b)) := by
  rw [q.encoded,q.source]
  exact (Shell.verdict (q.entered b)).1

end Pair
end Rule30.Watched.Control.Seven.Edge.Sound.Envelope
