import Rule30.ForwardLoomStrideProduct

/-! The upper contact row depends on a launch residue. Since the
initial row has a blank right exterior the same holds for it. -/
namespace Rule30.ForwardLoom.Duel.Layout
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Focus.Path (seed)

variable {p : CTS.Program} (s : Layout p) (b : Bool)

def Aligned (e : Nat) := ∃ k,e+s.age=launch s.address [b]+2^(s.address+2)*k

theorem seenAt {e : Nat} (a : s.Aligned b e) (h : Enough s.east s.ticks) :
    run (s.start e) s.ticks=s.picture [b] := by
  obtain ⟨k,g⟩ := a
  dsimp only [start,line,panel,ticks,picture]
  rw [contactRow _ _ _ ((seed p).P*s.age) h]
  funext i
  by_cases t : i<pin s.east
  · exact commonReading _ _ _ _ _ t
  rw [crossing _ _ _ _ (by omega),crossing _ _ _ _ (by omega),view,g,
      (seed p).periodic _ _ _ _ (by
        have := (seed p).decreasing (by omega : s.address+1<s.address+2)
        omega)]
  rfl

theorem level :
    s.picture [b] s.tap=s.sense ↔ b=true := by
  have g := Rotor.Front.Pair.Compass.Queue.Flare.Key.head
    (c:=Focus.age (seed p) 0) (n:=launch s.address [b]) (j:=s.address) (w:=[b])
    (Nat.zero_add _)
  rw [Focus.polarity,Focus.location,Focus.aged,Nat.zero_add] at g
  rw [picture,tap,crossing _ _ _ _ (Int.le_refl _),Int.sub_self,Int.add_zero]
  exact g.trans (by simp)

theorem identical {e d : Nat} (a : s.Aligned b e) (g : s.Aligned b d)
    (h : Enough s.east s.ticks) : s.start e=s.start d := by
  apply Classical.byContradiction
  intro z
  apply run_ne_of_bounded (r:=s.left+↑s.width) z _ s.ticks
  · rw [s.seenAt b a h,s.seenAt b g h]
  intro i hi
  rw [blank _ _ _ (by omega),blank _ _ _ (by omega)]

end Rule30.ForwardLoom.Duel.Layout
