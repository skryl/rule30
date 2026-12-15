import Rule30.CompassGrowthCounterRaceFeedbackBank

/-!
Sites 6 and 7 now suffice to force the alarm. The last
three unknown bits of the cone are checked exhaustively.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Queue.Flare (Base lit)
open Center.Reverse (word short)

def lens (u : Fin 8) := 0x220fa + 2^19*u.val
def optic (u : Fin 8) (j : Int) := (lens u).testBit (j+11).toNat

private theorem picture (u : Fin 8) (i : Fin 22) :
    (lens u).testBit i.val=
      if i.val<17 then wall (↑i.val-11)
      else if i.val<19 then decide (i.val=17)
      else u.val.testBit (i.val-19) := by decide +revert +kernel

def seen (u : Fin 8) (t : Nat) :=
  let s := Four.sweep 1 (lens u) t
  s.testBit (9-t)=false ∧ s.testBit (10-t)=false ∧
    s.testBit (11-t)=true ∧ s.testBit (12-t)=true

private theorem check (u : Fin 8) (t : Fin 10) : seen u t.val ↔ t.val=9 := by
  unfold seen
  decide +revert +kernel

theorem fire {z : Row} (h : Base z 6 (color 6)) (l : z 6=true) (r : z 7=false) :
    Queue.Flare.first z 9 := by
  let u : Fin 8 := ⟨word z 8 3,short ..⟩
  have f : Switch.Strip (optic u) (-11) (lens u) := by
    intro i
    rw [optic,show ((-11:Int)+↑i+11).toNat=i by omega]
  have m {t : Nat} (q : t≤9) (j : Int) (a : -2≤j) (b : j≤1) :
      run z t j=(Four.sweep 1 (lens u) t).testBit ((j+11).toNat-t) := by
    have e : run z t j=run (optic u) t j := by
      apply light_cone
      intro k w d
      have c := picture u ⟨(k+11).toNat,by omega⟩
      dsimp only at c
      rw [optic,c]
      split
      · rw [h k (by omega),wall]
        apply Queue.Flare.same
        unfold color
        omega
      split
      · rcases (show k=6 ∨ k=7 by omega) with e|e
        · rw [e,l];decide
        · rw [e,r];decide
      unfold u
      dsimp only
      rw [Center.word_bit z 8 (by omega),show (8:Int)+↑((k+11).toNat-19:Nat)=k by omega]
    rw [e,←f.after t,Ruler.frame]
    congr 1
    omega
  have g {t : Nat} (q : t≤9) : lit (run z t) ↔ t=9 := by
    rw [lit,m q _ (by decide) (by decide),m q _ (by decide) (by decide),
      m q _ (by decide) (by decide),m q _ (by decide) (by decide)]
    exact check u ⟨t,by omega⟩
  refine ⟨(g (by decide)).mpr rfl,?_⟩
  intro t q v
  exact Nat.ne_of_lt q ((g (by omega)).mp v)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
