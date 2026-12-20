import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowOp
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The shared-duration instruction reads zero on one physical site and admits a single independent unsigned input pin.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

variable {a c : Bool}

theorem Op.zero (o : Op) (hn : 2≤n) (h : Running x n i a) (d : drop x n=o.raw b s) :
    steps x 2271 (n+3210)=decide (i=0) := by
  rw [raw] at d
  obtain ⟨u,t⟩ := pair hn h d
  rw [Nat.add_comm i] at u
  have q : trace (steps x 2256) (n+3200) 2256=stack 188 := u.initial.split.1
  let y := fillTrace (stack 188) (Project.select o.bit s)
  have e : drop (steps x 2256) (n+3200)=o.key.load (fillTrace (stack 101) y) := by
    rw [Repeat.before,q,t,shiftStock,Meter.Key.load,reserve,Repeat.unpacked]
  have k := u.delay.zero (by omega) (o.key.open e)
  rw [Meter.probe,←steps_add] at k
  exact k

theorem Op.switch (o : Op) (p : Prefix w n) (b c : Bool) (s : Tape) :
    steps (w (o.raw b s)) 2=RingScan.replace (steps (w (o.raw c s)) 2) (n+985) b :=
  literal p b c _

theorem prefixLength (seq : List Bool) : Prefix (prefixTape seq) (Field.width seq) := by
  induction seq with
  | nil => exact append []
  | cons r rs ih => exact (fixed (Field.raw r).testBit (extent r)).thenDo ih

theorem Op.size (o : Op) (b : Bool) : Prefix (o.raw b) 5308 := by
  have q : Prefix stage 958 := (append prepare).thenDo (append bury)
  have r : Prefix release 2118 := (append openFirst).thenDo (append transfer)
  have g := prefixLength o.key.word
  rw [o.key.footprint] at g
  exact q.thenDo ((widthBlock b).thenDo (r.thenDo (g.thenDo (Project.prefixSize o.bit))))

theorem Op.commute (o : Op) (b : Bool) (s : Tape) (k : Nat) :
    fillTrace (stack k) (o.raw b s)=o.raw b (fillTrace (stack k) s) := by
  rw [raw,raw,(panel false b).shift,shiftStock,(Project.write o.bit (false,false)).shift]

theorem Op.moveReserve (o : Op) (b : Bool) (s : Tape) (k : Nat) :
    reserve k (o.raw b s)=o.raw b (reserve k s) := by
  have q := o.commute b (reserve k s) k
  rw [reserve,Repeat.packed] at q
  rw [reserve,reserve,←q,Repeat.unpacked]

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
