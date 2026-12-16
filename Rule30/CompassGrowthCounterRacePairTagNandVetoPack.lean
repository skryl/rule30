import Rule30.CompassGrowthCounterRacePairTagNandResult

/-!
A finite comparison tool for the receiver. Pack an interval of
the contact row, advance its exact light cone, and project any
sample whose cone stays inside that interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Center.Reverse (word)
open Cancel (meet)

theorem cat (z : Row) (j : Int) (a b : Nat) :
    word z j (a+b)=word z j a+2^a*word z (j+↑a) b := by
  induction a generalizing j with
  | zero => simp [word]
  | succ a ih =>
    rw [Nat.succ_add,word,word,ih,Nat.mul_add,Nat.pow_succ,
      show j+↑(a+1:Nat)=j+1+↑a by omega,
      Nat.mul_comm (2^a) 2,Nat.mul_assoc]
    omega

def view (j : Int) (v t : Nat) (i : Int) :=
  (Four.sweep 1 v t).testBit ((i-j).toNat-t)

theorem packed {z : Row} {j i : Int} {k t v : Nat} (h : word z j k=v)
    (l : j≤i-↑t) (b : i+↑t<j+↑k) :
    run z t i=view j v t i := by
  let p : Row := fun r => v.testBit (r-j).toNat
  have g : Switch.Strip p j v := by
    intro a
    dsimp only [p]
    rw [show (j+↑a-j).toNat=a by omega]
  have e : run z t i=run p t i := by
    apply light_cone
    intro r u w
    unfold p
    rw [←h,Center.word_bit _ _ (by omega),show j+↑(r-j).toNat=r by omega]
  rw [e,view,←g.after t,Ruler.frame]
  congr 1
  omega

theorem cold_packed (n : Nat) :
    word (run (seed n (some false)) (meet n)) (-12) 45=word (Cancel.port true false) (-12) 45 := by
  have g := Cancel.untouched (Nat.le_refl n) (Nat.lt_succ_self n)
  rw [decide_eq_true rfl] at g
  exact Center.words_equal (fun _ h => g _ (by omega) (by omega))

def base := word (Cancel.port true false) (-12) 45
def narrow (t : Nat) := view (-12) base (6+t)

theorem cold_sample (n : Nat) (t : Nat) (j : Int) (a : -12≤j-↑(6+t:Nat))
    (b : j+↑(6+t:Nat)<33) : run (panel n false) t j=narrow t j := by
  rw [panel,tick_eq,←run_add,Nat.add_assoc,run_add]
  exact packed (cold_packed n) a b

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
