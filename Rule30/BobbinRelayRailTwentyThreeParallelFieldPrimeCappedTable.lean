import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCappedWord

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The trigger carries a payload. On the first hit, all sixteen Boolean maps
of the two low packet bits are present simultaneously at fixed positions.
-/

namespace Field.Pair.Prime.Capped
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rotor
open Rotor.Cap (detector)
open Rule30.Selector.Weighted.Receiver.Live (bell)

variable {α : Type} {x y s : Tape} {n b q e t : Nat}

def site (f : Fin 16) : Int := 2036-↑(Rotor.Table.pin f)

theorem range (f : Fin 16) : 2012≤site f ∧ site f≤2036 := by
  have h := Rotor.Table.inside f
  unfold site
  omega

theorem payload (h : Ready x n q b) (r : q≤4*e+8) (f : Fin 16) :
    Rule30.run (board x n b e) (clock q) (site f)=f.val.testBit (q%4) := by
  have l := (fires h r).1
  have k := range f
  rw [front x (by omega),station,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    show -10984+site f=(-8948-↑(Rotor.Table.pin f):Int) by unfold site;omega]
  exact Terminal.answer h.large h.loaded h.stock h.inside ((first h _).mpr rfl) f
    (by unfold Terminal.date;omega)

end Field.Pair.Prime.Capped

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
