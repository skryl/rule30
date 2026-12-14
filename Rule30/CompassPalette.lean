import Rule30.CompassHue
import Rule30.CompassWhole

/-!
Eleven fixed inputs suffice for either logical value after any
number of ten-tick advances. Their variations occupy at most
ninety initial cells beyond an identical marker.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Palette
open Ruler
open Motion (Tape)

def initial := Compass.full false (Wake.input 0)
def sheet (i : Nat) := shift (frame initial (10*i)) (-9*i)

def seed (i : Nat) (w : Tape) : Row := fun j =>
  if j<0 then w (-1-j).toNat else sheet i j

theorem launch : Lane .right initial 0 197 := (Wake.input_ok 0).1.noKick

theorem plain (i : Nat) (j : Int) (lt : j<197) : sheet i j=stock 0 j := by
  have h := (Lane.right launch i).1.early (j+ -9*i) (by omega)
  rw [sheet,shift,h,stock,stock]
  apply bit.same
  omega

theorem active (i : Nat) (w : Tape) : Ready 1 w (seed i w) := by
  refine ⟨⟨?_,?_,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩,fun d => ?_⟩
  · intro j lo hi
    rw [seed,if_neg (by omega),plain i j hi]
  · intro l hl
    change seed i w (197+l)=(17:Nat).testBit l
    rw [seed,if_neg (by omega),sheet,shift,show (197:Int)+l+ -9*i=197-9*i+l by omega]
    exact (Lane.right launch i).1.2.1.1 _ hl
  rw [seed,if_pos (by omega),show (-1-(-1-(d:Int))).toNat=d by omega]

theorem blank (i : Nat) (w : Tape) (j : Int) (lo : 202+9*(i:Int)≤j) :
    seed i w j=false := by
  rw [seed,if_neg (by omega),sheet,shift]
  have a (n : Nat) (m : Int) (e : 202≤m) : frame initial n m=false := by
    induction n generalizing m with
    | zero =>
      rw [origin,initial,Compass.full,if_neg (by omega),Wake.input,Wake.seed,if_neg (by omega),
        Nat.zero_testBit]
    | succ n ih =>
      rw [add,tick,ih _ e,ih _ (by omega),ih _ (by omega)]
      rfl
  exact a _ _ (by omega)

theorem stock_seed (i : Nat) (w : Tape) : Compass.full false (seed i w)=sheet i := by
  funext j
  rw [Compass.full,seed]
  split
  · rw [plain _ _ (by omega),Bool.false_and,Bool.xor_false]
  rfl

theorem sample (i k : Nat) :
    Cases.read (sheet i) 197 k=Cases.read initial 197 (k+i) := by
  have a := (Cases.color_at (Lane.right launch i).1 k).1
  have b := (Cases.color_at (active i Schedule.bare).1.noKick k).1
  change run (Compass.full false (seed i Schedule.bare)) (10*k+4) (197+k+5)=
    Cases.read (Compass.full false (seed i Schedule.bare)) 197 k at b
  rw [stock_seed,sheet,Wake.displaced,show (197:Int)+k+5+ -9*i=197-9*i+k+5 by omega,a,
    Cases.shifted,Nat.add_comm i] at b
  exact b.symm

theorem palette (w : Tape) (k : Nat) (z : Bool) :
    ∃ i≤10, Cases.read (Compass.full false (seed i w)) 197 k=z := by
  obtain ⟨i,le,e⟩ := Cases.both launch k z
  exact ⟨i,le,by rw [stock_seed,sample,e]⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Palette
