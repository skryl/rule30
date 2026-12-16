import Rule30.CopperWarpCommand
import Rule30.DoubleRelayBobbinTrackDelay

/-! Any active finite two-counter program. The table and tape feed the real eight-phase compiler. The Switch folds growth writes, captures their broadcast flag, and applies the two next-PC halt bits. -/
namespace Rule30.Copper.Warp
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Rotor.Front.Pair.Compass hiding base ray
open Queue.Fast (Clock raw shape)
open Queue.Flare (Base inspect interior)
open Queue.Binary (age parse elapsed)
open Queue.Flare.Focus.Path (live)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Toggle (join ray plain)
open Queue.Dial
set_option Elab.async false
open DoubleRelay.Bobbin
open Weave.Counter (Program Cell controller width chosen pack order stopping jump Fits)
set_option maxRecDepth 4096
variable {Q : Type}

structure Assembly (Q : Type) where
  a : Track.Alphabet (Cell Q)
  p : Program Q
  s : Two.Config Q
  k : Nat
  fits : Fits s k
  active : ¬Two.stopped p s

namespace Assembly
variable (y : Assembly Q)

def c := controller y.p
def w := Weave.Counter.encode y.s y.k
def payload := y.a.program y.c
def table := Track.Shape.table y.payload
def initial := Weave.input (y.a.input y.c y.w)
def zero := decide (chosen (order y.p y.s.pc) y.s=0)
def tableBit (b : Bool) :=
  let o := order y.p y.s.pc
  stopping y.p (if o.down && b then o.zero else o.next)
def output := stopping y.p (Two.step y.p y.s).pc
def stage := localPass y.c y.w
def cmd := script y.c y.tableBit y.w
def line (d : Nat) : Link := ⟨y.table,y.initial,y.cmd,d⟩

theorem eight : y.table.size=8 := rfl

theorem safe : Weave.Counter.Safe y.c y.w :=
  (Weave.Counter.simulation _ _ _ y.fits).1

theorem correct :
    Halts CTS.next CTS.halted (CTS.initial y.table y.initial) ↔
      Halts (Two.step y.p) (Two.stopped y.p) y.s := by
  have f := Weave.Counter.simulation y.p _ _ y.fits
  exact (y.a.correct y.c (Weave.Counter.nonempty y.p)
    (Weave.Counter.present _ _) f.1).trans f.2

theorem mode : Track.kind y.c y.w=.localStep := by
  unfold w Weave.Counter.encode pack
  rw [Weave.Index.kind_array _ _ _ (Weave.Counter.positive _)]
  change (if stopping y.p y.s.pc then Track.Kind.halt else .localStep)=_
  rw [if_neg (fun h => y.active ((Weave.Counter.halting _ _).mp h))]

theorem generated : (Track.step y.c y.w).any y.c.flag=y.zero := by
  rw [c,w,(Weave.Counter.grow y.p _ _ y.fits y.active).step]
  exact (Weave.Index.broadcast _ 0 _ _ _ (fun i _ =>
    Weave.Counter.firstFlag y.p y.s _ i (Weave.Counter.room y.s y.k y.fits))
    (Weave.Counter.positive _)).1

theorem lookup : y.tableBit y.zero=y.output := by
  rw [output,←Weave.Counter.execute_eq y.p y.s y.active,Weave.Counter.execute,tableBit,zero]
  unfold jump
  split
  · rfl
  simp only [Weave.Counter.changed]
  split <;> rfl

theorem marked : y.output=true ↔ Two.stopped y.p (Two.step y.p y.s) :=
  Weave.Counter.halting _ _

theorem register : y.cmd.foldl applyTo .first=pin y.output := by
  rw [cmd,emitted _ _ _ y.mode,y.generated,y.lookup]

theorem zeroWire (d : Nat) :
    let l := y.line d
    run l.row (l.test y.stage.length) (l.address y.stage.length)=y.zero := by
  apply (y.line d).wire y.stage [convert y.tableBit] rfl
  rw [stage,gathered _ _ y.mode,y.generated]

theorem haltWire (d : Nat) :
    let l := y.line d
    run l.row l.contact l.pos=y.output :=
  (y.line d).carry y.register

theorem widthOnly : y.cmd.length=4*width y.k+3 := by
  rw [cmd,size,w,Weave.Counter.encode,pack,Weave.Index.array_length]

end Assembly

end Rule30.Copper.Warp
