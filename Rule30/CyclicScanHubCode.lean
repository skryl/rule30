import Rule30.CyclicScanHubInstall

/-! One finite patch over common periodic exteriors. Its dimensions
depend only on the number of records and the three program lengths. -/
namespace Rule30.CyclicScan.Hub
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def code (r : Nat) (parse : List Bool → Board × Bool × Input) : Encoding where
  left := CyclicScan.Canal.left
  right := HiddenTile.Station.code.right
  start := fun _ => 42
  data := fun v =>
    let c := parse v
    List.ofFn fun i : Fin (extent r c.2.2.length c.1-42).toNat =>
      seed r c.1 c.2.1 c.2.2 (42+↑i.val)

theorem encoded (r : Nat) (parse : List Bool → Board × Bool × Input) (v : List Bool) :
    let c := parse v
    (code r parse).row v=seed r c.1 c.2.1 c.2.2 := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  generalize parse v=c
  rcases c with ⟨ps,z,p⟩
  dsimp only
  split
  · rename_i l
    simp only [Period.read,CyclicScan.Canal.left,List.get_eq_getElem,List.length_ofFn,
      List.getElem_ofFn]
    rw [CyclicScan.Canal.background,←start,show (41:Int)-↑(42-i-1).toNat=i by omega]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (42:Int)+↑(i-42).toNat=i by omega]
  rename_i h
  simp only [List.length_ofFn] at h
  have a : 42≤extent r p.length ps := by
    unfold extent origin Board.origin Board.entry east Choice.portAt CyclicScan.Canal.contact CyclicScan.Canal.base launch
    omega
  rw [seed,CyclicScan.Canal.load,
    if_neg (by unfold extent at *;unfold Gate.lip launch at *;omega),raw,
    if_neg (by unfold extent at *;omega),if_neg (by unfold extent at *;omega)]
  simp only [HiddenTile.Station.code,Period.read,List.get_eq_getElem,List.length_ofFn,
    List.getElem_ofFn]
  change (HiddenTile.tile false).testBit _=(HiddenTile.tile false).testBit
    ((i+147-origin r p.length ps-launch p.length)%26).toNat
  apply congrArg ((HiddenTile.tile false).testBit)
  unfold extent at *;omega

end Rule30.CyclicScan.Hub
