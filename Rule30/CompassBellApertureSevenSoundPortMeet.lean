import Rule30.CompassBellApertureSevenSoundPortStrideCode
import Rule30.CompassBellApertureSevenSoundPortBit
import Rule30.WatchHeadCanalFit

/-! Independent western and eastern counts. The former is installed
by left-permutive inversion against an unperturbed background.
The latter is an ordinary packet. Their common boundary is fixed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def date (k : Nat) := 193+1677*k
def contact (k : Nat) := 258+1677*k
def pin (k : Nat) : Int := 7-↑(date k)
def west (k : Nat) : Row :=
  Latch.fit Compare.base (date k) 7 (Sentry.flip (run Compare.base (date k)) 7)
def east (k : Nat) : Row := Stride.setup k 0
def row (m n : Nat) : Row := fun i => if i≤0 then west m i else east n i
def leftSize (k : Nat) := 533*(16+129*k)
def rightSize (k : Nat) := 533*k+98

variable {m n t : Nat} {i : Int}

theorem sides (m n : Nat) :
    (∀ i≤0,row m n i=west m i) ∧ (∀ i>0,row m n i=east n i) :=
  ⟨fun _ h=>if_pos h,fun _ h=>if_neg (by omega)⟩

theorem target (m : Nat) :
    run (west m) (date m)=Sentry.flip (run Compare.base (date m)) 7 := by
  funext i
  have e := congrFun (Latch.fitted Compare.base (date m) 7
    (Sentry.flip (run Compare.base (date m)) 7)).1 i
  change run (west m) (date m) i=(if i≤7 then _ else run Compare.base (date m) i) at e
  rw [e]
  split
  · rfl
  rw [Sentry.flip,Tower.trial,if_neg (by omega)]

theorem westFlight (m t : Nat) :
    Rightmost (run (west m) t) (run Compare.base t) (pin m+↑t) := by
  suffices h : Rightmost (west m) Compare.base (pin m) from h.after t
  have a : ∀i>pin m,west m i=Compare.base i :=
    fun i g => (Latch.fitted Compare.base (date m) 7
      (Sentry.flip (run Compare.base (date m)) 7)).2 0 (by omega) i (by unfold pin at g;omega)
  have b : run (west m) (date m) 7≠run Compare.base (date m) 7 := by
    rw [target,Sentry.flip,Tower.trial,if_pos rfl]
    cases run Compare.base (date m) 7 <;> decide
  obtain ⟨j,h⟩ := exists_rightmost (fun e=>b (by rw [e])) a
  have f : Rightmost (run (west m) (date m)) (run Compare.base (date m)) 7 := by
    refine ⟨b,?_⟩
    intro i hi
    rw [target,Sentry.flip,Tower.trial,if_neg (by omega)]
  have z := (h.after (date m)).unique f
  rwa [show pin m=j by unfold pin;omega]

theorem leftTail (m : Nat) : Lower (west m) (-↑(leftSize m)) 0 := by
  have h : Lower (run (west m) (date m)) 0 (date m) := by
    intro j
    rw [target,Sentry.flip,Tower.trial,if_neg (by omega),Sound.Port.wall]
  have e : Lower (run (west m) (date m)) (0-41*↑(10:Nat)) 8 :=
    (lowerMany h 10).phase (by unfold date;omega)
  have q := lowerMany (Latch.west e) 5
  rw [show (0:Int)-41*↑(10:Nat)-41*↑(date m)-41*↑(5:Nat)= -↑(leftSize m) by
    unfold leftSize date;omega] at q
  exact q.phase (by decide)

theorem rightTail (n : Nat) (g : ↑(rightSize n)<i) : east n i=false := by
  unfold rightSize at g
  rw [east,Stride.setup,lay,if_neg (by unfold lane;omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0xadb<2^16 by decide)
    (Nat.pow_le_pow_right (by decide) (by unfold lane;omega)))

theorem baseWest (h : Lower (run (east n) t) 0 t) :
    West (run (east n) t) (run Compare.base t) 0 := by
  intro i hi
  rw [show i=0-↑((0:Int)-i).toNat by omega,h,Sound.Port.wall]

theorem shared (n : Nat) : West (east n) Compare.base 0 :=
  baseWest (t:=0) (Stride.wall n 0 false)

theorem flight (m n t : Nat) :
    Rightmost (run (row m n) t) (run (east n) t) (pin m+↑t) := by
  suffices h : Rightmost (row m n) (east n) (pin m) from h.after t
  have z : pin m≤0 := by unfold pin date;omega
  have f : Rightmost (west m) Compare.base (pin m) := by
    simpa only [run,Int.natCast_zero,Int.add_zero] using westFlight m 0
  refine ⟨?_,?_⟩
  · rw [(sides m n).1 _ z,shared n _ z]
    exact f.1
  intro i hi
  by_cases l : i≤0
  · rw [(sides m n).1 _ l,shared n _ l,f.2 _ hi]
  exact (sides m n).2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
