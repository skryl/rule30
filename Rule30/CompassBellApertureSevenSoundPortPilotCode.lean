import Rule30.CompassBellApertureSevenSoundPortPilotClock

/-! All slots use one fixed periodic western exterior, one blank
eastern exterior, and the same stationary detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Compass.Pulse (Word)

def width (s : Slot) := (s.root+↑s.z.length+1-(0:Int)).toNat

def encode (select : Word → Slot) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := (0:Int)+1
  data w := List.ofFn fun i : Fin (width (select w)) =>
    (select w).row w ((0:Int)+1+↑i.val)

theorem placed (select : Word → Slot) (w : Word) :
    (encode select).row w=(select w).row w := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  let s := select w
  by_cases h : i≤(0:Int)
  · rw [if_pos (by change i<(0:Int)+1;omega),wall_read]
    change ground 0 ((0:Int)+1-i-1).toNat=s.row w i
    have a := s.back w ((0:Int)+1-i-1).toNat
    rwa [show (0:Int)-↑((0:Int)+1-i-1).toNat=i by omega,eq_comm] at a
  rw [if_neg (by change ¬i<(0:Int)+1;omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show (0:Int)+1+↑(i-((0:Int)+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn] at a
  change ¬(i-((0:Int)+1)).toNat<width s at a
  unfold width at a
  have q := s.start w i (by omega)
  rw [Latch.translate,Latch.blank _ _ (by omega)] at q
  rw [show (select w).row w i=false from q]
  simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
