import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarryAlarm

/-!
A fixed spatial alarm. Start the protected nine-bit band at
site 4 in phase ten. Its negative cases differ in bit six,
with the two packed words 163 and 227. Both exclude 10011
at sites 5 through 9 for every subsequent phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry
namespace Wall
open Queue.Flare (Band Base bit)
open Center.Reverse (word)

def detector : Detector := ⟨5,[true,false,false,true,true],by decide⟩
def block (n : Nat) := 4*n+3
def wordIn (n : Nat) (y x : Bool) := input (block n) y x
def date (n : Nat) := idle (block n)+17
def edge (n : Nat) := start (block n)

def template (x : Bool) : Row := fun i =>
  if i<4 then bit (Cancel.color 10+(i-4))
  else decide (i=4 ∨ i=5 ∨ i=9 ∨ (i=10 ∧ x=true) ∨ i=11)

def locked (z : Row) (i : Nat) := Band z 4 (Cancel.color i) 9 (Cancel.limit i)

variable {n i j t : Nat} {z : Row} {x y : Bool}

theorem length (n : Nat) : idle (block n)=144*(n+1) := by unfold idle block;omega
theorem date_eq (n : Nat) : date n=16*(9*(n+1)+1)+1 := by rw [date,length];omega
theorem offset (n : Nat) : edge n+↑(date n)=11 := by unfold edge start arrival date;omega

theorem fires (z : Row) : detector.fires z ↔
    z 5=true ∧ z 6=false ∧ z 7=false ∧ z 8=true ∧ z 9=true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,
           h ⟨3,by decide⟩,h ⟨4,by decide⟩⟩
  rintro ⟨a,b,c,d,e⟩ ⟨k,l⟩
  change k<5 at l
  rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  exact e

theorem ready (x : Bool) : locked (template x) 10 := by
  constructor
  · intro j h
    rw [template,if_pos h]
  cases x <;> decide +kernel

theorem locked.tick (h : locked z i) (l : i<11) : locked (step z) ((i+1)%11) := by
  have v := Band.next h (Cancel.closed l)
  rw [show Queue.Flare.back false=0 by rfl,Int.sub_zero,Int.sub_zero] at v
  apply v.phase
  unfold Cancel.color;omega

private def forbidden : Nat :=
  3*2^50+3*2^114+3*2^178+3*2^242+3*2^306+3*2^370+3*2^434+3*2^498

private theorem forbidden_bits : ∀w : Fin 512,w.val.testBit 1=true → w.val.testBit 2=false →
    w.val.testBit 3=false → w.val.testBit 4=true → w.val.testBit 5=true →
    forbidden.testBit w.val=true := by decide +kernel

private theorem safe : ∀s : Fin 11,Cancel.limit s.val &&& forbidden=0 := by decide +kernel

theorem locked.excludes (h : locked z i) (l : i<11) : ¬detector.fires z := by
  intro f
  obtain ⟨a,b,c,d,e⟩ := (fires z).mp f
  have g := forbidden_bits ⟨word z 4 9,Center.Reverse.short ..⟩
  dsimp only at g
  repeat' rw [Center.word_bit _ _ (by decide)] at g
  have q := congrArg (fun v : Nat => v.testBit (word z 4 9)) (safe ⟨i,l⟩)
  dsimp only at q
  rw [Nat.testBit_and,h.2,g a b c d e] at q
  simp at q

theorem quiet (x : Bool) : ¬detector.eventually (template x) := by
  have e (t : Nat) : locked (run (template x) t) ((10+t)%11) := by
    induction t with
    | zero => exact ready x
    | succ t ih =>
      rw [run,show (10+(t+1))%11=((10+t)%11+1)%11 by omega]
      exact ih.tick (by omega)
  rintro ⟨t,h⟩
  exact (e t).excludes (by omega) h

end Wall

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
