import Rule30.CompassGrowthCounterRaceGridOut

/-!
Instruction-by-instruction simulation, including all ordinary
ticks between successive samples. A positive terminal report
may arrive later than the last source instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Stop (detector)
open Rebound (digit)

variable {b : Board} {x m i k : Nat}

theorem advanceEntry (a : Ready b x m k) :
    Advances (root x m) (east x) (b.atTick (b.date x m)) := by
  rw [Advances,first x a.room.active]
  refine ⟨293,_,enterY a.room,?_,Board.dark ?_⟩
  · rw [Board.later,←checkFirst]
    exact .debit a (by decide) a.room.active
  have g := a.room.eastBound (i:=1) a.room.active
  rw [checkFirst] at g
  omega

theorem advanceStart (a : Ready b 0 m k) :
    Advances (beginY m) 0 (b.atTick (b.date 0 m+25)) := by
  rw [Advances,openY a.room.active]
  refine ⟨268,_,startY a.room,?_,Board.dark ?_⟩
  · rw [Board.later,Nat.add_assoc]
    exact .debit a (by decide) a.room.active
  have g := a.room.eastBound (i:=1) a.room.active
  rw [checkFirst] at g
  omega

theorem advanceTerminal (a : Ready b x m k) :
    Advances (debit x m m) (spot x m) (b.atTick (check b x m m)) := by
  have l := a.room.eastBound (Nat.le_refl _)
  cases a with
  | hot h e p =>
    rw [Advances,yes x e]
    refine ⟨1,_,accept h e,?_,Board.dark (by omega)⟩
    rw [Board.later]
    exact .stop (Board.positive p (by omega))
  | cold h e p =>
    rw [Advances,no x e]
    refine ⟨1,_,reject h e,?_,Board.dark (by omega)⟩
    rw [Board.later]
    exact .grow (Board.negative p _)
  | pass h e p =>
    rw [Advances,turn x e]
    refine ⟨17,_,away h e,?_,Board.dark l⟩
    rw [Board.later,←westFirst]
    exact .back ⟨h,e,p⟩ (Nat.zero_le _)

theorem advanceDebit (a : Ready b x m k) (l : i≤m) :
    Advances (debit x m i) (spot x i) (b.atTick (check b x m i)) := by
  by_cases f : i=m
  · subst i;exact advanceTerminal a
  have q : i<m := by omega
  by_cases g : digit i=2
  · rw [Advances,give x q g]
    have r := a.room.eastBound l
    refine ⟨1,_,grant a.room q g,?_,Board.dark (by omega)⟩
    rw [Board.later]
    exact .credit a q g
  rw [Advances,skip x q g]
  have u := a.room.eastBound (i:=i+1) q
  rw [checkNext] at u
  refine ⟨286,_,through a.room q g,?_,Board.dark (by omega)⟩
  rw [Board.later,←checkNext]
  exact .debit a (by omega) q

theorem advanceCredit (a : Ready b x m k) (l : i<m) (g : digit i=2) :
    Advances (credit x m i) (spot x i+1) (b.atTick (check b x m i+1)) := by
  rw [Advances,earned x m g]
  have u := a.room.eastBound (i:=i+1) l
  rw [checkNext] at u
  refine ⟨285,_,granted a.room l g,?_,Board.dark (by omega)⟩
  rw [Board.later,Nat.add_assoc,show 1+285=286 by decide,←checkNext]
  exact .debit a (by omega) l

theorem advanceBack (a : Turn b x m k) (l : i≤quote x m) :
    Advances (back x m i) (reach x m i) (b.atTick (west b x m i)) := by
  have p := a.room.westBound l
  by_cases e : i=quote x m
  · subst i
    rw [Advances,again]
    refine ⟨1,_,arrive ..,?_,Board.dark p⟩
    rw [Board.later,a.next]
    exact .beginY a.later
  have g : i<quote x m := by omega
  rw [Advances,paid g]
  refine ⟨1,_,toward _ g,?_,Board.dark p⟩
  rw [Board.later];exact .refill a g

theorem advanceRefill (a : Turn b x m k) (l : i<quote x m) :
    Advances (refill x m i) (reach x m i-1) (b.atTick (west b x m i+1)) := by
  rw [Advances,filled]
  have g := a.room.westBound (i:=i+1) l
  rw [westNext] at g
  refine ⟨857,_,pay ..,?_,Board.dark (by omega)⟩
  rw [Board.later,←westNext]
  exact .back a l

theorem At.advance {c : State} {z : Row} {j : Int} (a : At c j z) (p : ¬done c) :
    Advances c j z := by
  cases a with
  | enter h => exact advanceEntry h
  | beginY h => exact advanceStart h
  | debit h _ l => exact advanceDebit h l
  | credit h l e => exact advanceCredit h l e
  | back h l => exact advanceBack h l
  | refill h l => exact advanceRefill h l
  | stop => exact False.elim (p rfl)
  | grow g => exact ⟨1,_,⟨0,rfl,Int.add_zero _⟩,.grow (March.later g 1),fun n _ h => g ⟨n,h⟩⟩

def simulation : Two.Realizes program detector where
  Rel c z := ∃ j,At c j z
  finish := by
    rintro c z ⟨j,a⟩ h
    exact a.finish h
  advance := by
    rintro c z ⟨j,a⟩ h
    obtain ⟨k,r,o,u,g⟩ := a.advance h
    exact ⟨k,o.bounds.1,⟨r,u⟩,g⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
