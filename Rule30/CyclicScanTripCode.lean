import Rule30.CyclicScanTripScan

/-! Finite input encoding with common 533-periodic and 26-periodic tails.
The reader and the command program are fixed before seeing the scan. -/
namespace Rule30.CyclicScan.Trip
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update)
open Routing.Op (LeftEq)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def extent (r m k : Nat) := point r m k+launch m+87

def code (r k : Nat) (p : Twin.Code) (parse : List Bool → Bool × Input) : Encoding where
  left := CyclicScan.Canal.left
  right := HiddenTile.Station.code.right
  start := fun _ => 1
  data := fun v =>
    let c := parse v
    List.ofFn fun i : Fin (extent r c.2.length k-1).toNat =>
      fromScan r k p c.1 c.2 (1+↑i.val)

theorem encoded (r k : Nat) (p : Twin.Code) (parse : List Bool → Bool × Input) (v : List Bool) :
    let c := parse v
    (code r k p parse).row v=fromScan r k p c.1 c.2 := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  generalize parse v=c
  rcases c with ⟨z,w⟩
  dsimp only
  split
  · rename_i l
    simp only [Period.read,CyclicScan.Canal.left,List.get_eq_getElem,List.length_ofFn,
      List.getElem_ofFn]
    rw [CyclicScan.Canal.background,←start,show (0:Int)-↑(1-i-1).toNat=i by omega]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (1:Int)+↑(i-1).toNat=i by omega]
  rename_i h
  simp only [List.length_ofFn] at h
  have a : 1≤extent r w.length k := by
    unfold extent point origin source baseAt Tempo.station CyclicScan.Canal.base launch
    omega
  rw [fromScan,CyclicScan.Canal.load,
    if_neg (by unfold extent at *;unfold Gate.lip launch at *;omega),raw,
    if_neg (by unfold extent at *;omega),if_neg (by unfold extent at *;omega)]
  simp only [HiddenTile.Station.code,Period.read,List.get_eq_getElem,List.length_ofFn,
    List.getElem_ofFn]
  change (HiddenTile.tile false).testBit _=(HiddenTile.tile false).testBit
    ((i+147-point r w.length k-launch w.length)%26).toNat
  apply congrArg ((HiddenTile.tile false).testBit)
  unfold extent at *
  omega

end Rule30.CyclicScan.Trip
