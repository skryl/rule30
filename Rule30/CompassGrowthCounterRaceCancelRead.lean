import Rule30.CompassGrowthCounterRaceCancelStrip

/-!
The two inputs are written by consecutive raw Rule 30 tests.
At the contact tick itself 6 is X zero and 13 is Y zero. The
earlier simultaneous-positive tests admit all four experimental
settings of these inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Queue.Flare (bit)
open Center (word_bit)
open Center.Reverse (word short)
open Stop (detector)

def sampleY (x y i : Nat) := run (seed x y) (base i+2)
def yZero (z : Row) := step z 13
def xZero (z : Row) := step z 7

variable {x y i : Nat}

private theorem lastY (y : Nat) :
    let z := run (upper (y+1)) (base y+2)
    z 12=false ∧ z 13=false ∧ z 14=true := by
  have a := ((incoming (y+1)).run (base y+2)).2
  unfold Queue.Flare.center Queue.Flare.site at a
  rw [show (18+(base y+2))%26=20 by unfold base;omega,
    show (9:Int)+13*↑(11*(y+1)+1:Nat)-↑((18+(base y+2))/2:Nat)=12 by unfold base;omega] at a
  have f : ∀ k : Fin 32, (Queue.Flare.flight 20).testBit k.val=true →
      k.val.testBit 0=false ∧ k.val.testBit 1=false ∧ k.val.testBit 2=true := by decide +kernel
  have z := f ⟨word (run (upper (y+1)) (base y+2)) 12 5,short ..⟩ a
  dsimp only at z
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide)] at z
  exact z

theorem yTest (a : i≤x) (b : i≤y) :
    let z := sampleY x y i
    z 11=false ∧ z 12=false ∧ z 13=false ∧ z 14=decide (i=y) := by
  have e (j : Int) (l : 11≤j) :
      sampleY x y i j=run (upper (y+1)) (base i+2) j :=
    ahead _ _ _ (by unfold right meet base;omega)
  have f (j : Int) (l : 11≤j) (h : j<head (y+1)-↑((base i+2)/2:Nat)) :
      sampleY x y i j=bit (90+j) := by
    rw [e j l,before _ _ h,periodic]
    apply Queue.Flare.same
    unfold base;omega
  refine ⟨(f _ (by decide) (by unfold head base;omega)).trans (by decide),?_⟩
  by_cases g : i=y
  · subst i
    rw [e _ (by decide),e _ (by decide),e _ (by decide),decide_eq_true rfl]
    exact lastY y
  rw [f _ (by decide) (by unfold head base;omega),f _ (by decide) (by unfold head base;omega),
    f _ (by decide) (by unfold head base;omega),decide_eq_false g]
  decide

theorem yGate (a : i≤x) (b : i≤y) :
    yZero (sampleY x y i)=decide (i=y) ∧
    ∀ v,yZero (Growth.replace (sampleY x y i) 14 v)=v := by
  obtain ⟨_,l,m,r⟩ := yTest a b
  have e (z : Row) : yZero z=localRule (z 12) (z 13) (z 14) := rfl
  exact ⟨by rw [e,l,m,r];simp [localRule],fun v => by simp [e,localRule,Growth.replace,l,m]⟩

theorem over (a : i≤x) (b : i≤y) :
    observed x y i 12=false ∧ observed x y i 13=decide (i=y) := by
  obtain ⟨l,m,r,_⟩ := yTest a b
  exact ⟨show localRule (sampleY x y i 11) (sampleY x y i 12) (sampleY x y i 13)=false by
    rw [l,m,r];rfl,(yGate a b).1⟩

theorem xTest (a : i≤x) (b : i≤y) :
    let z := observed x y i
    z 6=decide (i=x) ∧ z 7=false ∧ z 8=false := by
  dsimp only
  rw [floor a b (by decide) (by decide),floor a b (by decide) (by decide),
    floor a b (by decide) (by decide),if_pos rfl]
  exact ⟨rfl,rfl,rfl⟩

theorem xGate (a : i≤x) (b : i≤y) :
    xZero (observed x y i)=decide (i=x) ∧
      ∀ v,xZero (Growth.replace (observed x y i) 6 v)=v := by
  obtain ⟨l,m,r⟩ := xTest a b
  have e (z : Row) : xZero z=localRule (z 6) (z 7) (z 8) := rfl
  exact ⟨by rw [e,l,m,r];simp [localRule],fun v => by simp [e,localRule,Growth.replace,m,r]⟩

theorem common (g : x≤y) (j : Int) (l : j≤13) :
    observed x y x j=port true (decide (x=y)) j := by
  by_cases p : j≤11
  · rw [bottom g p,target,Growth.replace,port,if_neg (show j≠13 by omega)]
  obtain ⟨a,b⟩ := over (Nat.le_refl _) g
  rcases show j=12 ∨ j=13 by omega with rfl|rfl
  · rw [a];rfl
  rw [b];rfl

theorem finite (a : i<x) (b : i<y) (p q : Bool) :
    let z := Growth.replace (Growth.replace (observed x y i) 6 p) 13 q
    (∃ t≤34,detector.fires (run z t)) ↔ p≠q :=
  receiver (untouched (Nat.le_of_lt a) b) p q

theorem both (g : x≤y) :
    stable (Growth.replace (observed x y x) 13 true) := by
  apply accept
  intro j h
  rw [Growth.replace,common g j h]
  by_cases p : j=13
  · subst j;rfl
  simp [port,p]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
