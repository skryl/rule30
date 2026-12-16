import Rule30.CyclicScanCanalLoad

/-! A finite patch with the same period-533 western and
period-26 eastern tails at every length. The edge of the patch is
always 42. In particular the receiver starts inside a common medium. -/
namespace Rule30.CyclicScan.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def span (r m : Nat) := length (Gate.stage m) r
def extent (r m : Nat) := contact (span r m)+launch m+87
def seed (r : Nat) (v : List Bool) := setup (encode v) (span r (encode v).length)

def left : Period where
  bits := List.ofFn fun i : Fin 533 => ground 11 i.val
  positive := by rw [List.length_ofFn];decide

def code (r : Nat) : Encoding where
  left := left
  right := HiddenTile.Station.code.right
  start := fun _ => 42
  data := fun v => List.ofFn fun i : Fin (extent r (encode v).length-42).toNat =>
    seed r v (42+↑i.val)

theorem common (r m : Nat) : Room (Gate.stage m) (span r m) :=
  sized (by unfold Gate.stage;omega) r

theorem background (p i : Nat) : ground p (i%533)=ground p i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<533
    · rw [Nat.mod_eq_of_lt h]
    have v := ih (i-533) (by omega)
    rw [show i%533=(i-533)%533 by omega,v,ground,ground,field,field,
      show Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.column i=
          Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.column (i-533) by
        rw [←periodic (i-533),Nat.sub_add_cancel (by omega)]]

theorem start (r : Nat) (v : List Bool) : Lower (seed r v) 41 11 := by
  have q := (common r (encode v).length).protected (panel (encode v) _).1.1 (t:=0) (by omega)
  exact q

theorem encoded (r : Nat) (v : List Bool) : (code r).row v=seed r v := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i l
    simp only [Period.read,left,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
    rw [background,←start,show (41:Int)-↑(42-i-1).toNat=i by omega]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  rename_i h
  simp only [List.length_ofFn] at h
  have a : 42≤extent r (encode v).length := by unfold extent contact base launch;omega
  rw [seed,setup,load,if_neg (by unfold extent at *;unfold Gate.lip launch at *;omega),
    raw,if_neg (by unfold extent at *;omega),if_neg (by unfold extent at *;omega)]
  simp only [HiddenTile.Station.code,Period.read,List.get_eq_getElem,List.length_ofFn,
    List.getElem_ofFn]
  change (HiddenTile.tile false).testBit _=(HiddenTile.tile false).testBit
    ((i+147-contact (span r (encode v).length)-launch (encode v).length)%26).toNat
  apply congrArg ((HiddenTile.tile false).testBit)
  unfold extent at *;omega

end Rule30.CyclicScan.Canal
