import Rule30.CompassQueueFlareHeartbeat
import Rule30.DoubleRelayBobbinTrackQuietBeam

/-! Bare beam contact. The western medium is unchanged through the cell next to the incoming bit. Only two blanks for a high and five blanks for a low are needed on the eastern side. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}


def Cover (x : Row) (t : Nat) (a : Int) := Base (run x t) a 124

def Lock (x : Row) (a : Int) (i : Nat) :=
  Band x (a-2) (18+39*↑i) 9 (shield i)

theorem sends (h : Quiet.Beam x t a true r) (z : 2≤r) (w : Cover x t a) :
    Wave (run x t) (a+1) 2 := by
  rw [Wave,show center (a+1) 2=a by unfold center;omega]
  refine ⟨w,?_⟩
  have p : wrd (run x t) a 5%8=1 := by
    have f : wrd (run x t) a 3=1 := by
      rw [wrd,wrd,wrd,wrd,h.1,h.2 _ (by omega) (by omega),h.2 _ (by omega) (by omega)]
      rfl
    have s : wrd (run x t) a 5%16=wrd (run x t) a 4 := crop ..
    have v : wrd (run x t) a 4%8=wrd (run x t) a 3 := crop ..
    omega
  have f : ∀v : Fin 32,v.val%8=1 → (flight 2).testBit v.val=true := by decide
  exact f ⟨_,short (run x t) a 5⟩ p

theorem waits (h : Quiet.Beam x t a false r) (z : 5≤r) (w : Cover x t a) :
    Lock (run x t) a 10 := by
  constructor
  · intro i g
    rw [w _ (by omega)]
    exact same (by omega)
  have p : wrd (run x t) (a-2) 8=3 := by
    rw [wrd,wrd,wrd,wrd,wrd,wrd,wrd,wrd,wrd,
      w _ (by omega),w _ (by omega),show a-2+1+1=a by omega,h.1,
      h.2 _ (by omega) (by omega),h.2 _ (by omega) (by omega),h.2 _ (by omega) (by omega),
      h.2 _ (by omega) (by omega),h.2 _ (by omega) (by omega),
      show 124+(a-2-a)=122 by omega,show 124+(a-2+1-a)=123 by omega]
    decide
  have g : wrd (run x t) (a-2) 9%256=3 := (crop _ _ 8).trans p
  have f : ∀v : Fin 512,v.val%256=3 → (shield 10).testBit v.val=true := by decide +kernel
  exact f ⟨_,short (run x t) (a-2) 9⟩ g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
