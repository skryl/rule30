import Rule30.CompassGrowthCounterRaceFeedbackContact

/-!
DEC Y uses sites 4..7 on every visit. At the zero visit the
auxiliary bit at 4 is itself the transported literal. The two
outgoing bits occupy sites 5 and 6 one physical tick later.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Center.Reverse (word short)
open Stop (detector)

def zero (z : Row) := !step z 6
def stop (z : Row) := !step z 5
def sample (p y i : Nat) := run (board p p y) (visit p i)

theorem residues (i : Nat) :
    send (phase i)=true ↔
      i%13=0 ∨ i%13=1 ∨ i%13=3 ∨ i%13=5 ∨ i%13=9 ∨ i%13=10 := by
  exact (by decide +kernel : ∀ r : Fin 13,send r=true ↔
    r.val=0 ∨ r.val=1 ∨ r.val=3 ∨ r.val=5 ∨ r.val=9 ∨ r.val=10) (phase i)

theorem contactPins (p y : Nat) {i : Nat} (q : i≤y) :
    let z := sample p y i
    z 4=(decide (i=y) && send (phase i)) ∧ z 5=decide (i=y) ∧ z 6=false ∧ z 7=true := by
  have h := maskAt p y q
  have g := (by decide +kernel : ∀ v : Fin 512,(limit 6).testBit v.val=true →
    v.val.testBit 0=false ∧ v.val.testBit 1=true) ⟨word (sample p y i) 6 9,short ..⟩ h
  dsimp only at g
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide)] at g
  have m (j : Int) (a : j<6) := together p y (t:=visit p i)
    (by unfold meet visit;omega) (by unfold visit;omega) a
  refine ⟨?_,?_,g⟩
  · rw [sample,m _ (by decide)]
    by_cases e : i=y
    · subst i
      rw [boundary _ _ (by unfold edge ray;omega),read,decide_eq_true rfl,Bool.true_and]
    rw [behind _ _ (by unfold ray visit;omega),periodic,
      Queue.Flare.same (j:=250) (by unfold visit base;omega),decide_eq_false e,Bool.false_and]
    decide +kernel
  rw [sample,m _ (by decide)]
  by_cases e : i=y
  · subst i
    rw [←Nat.add_zero (visit p y),(ends p y (k:=0) (by decide)).1,decide_eq_true rfl]
    cases send (phase y) <;> decide +kernel
  rw [behind _ _ (by unfold ray visit;omega),periodic,
    Queue.Flare.same (j:=251) (by unfold visit base;omega),decide_eq_false e]
  decide +kernel

theorem raw (p y : Nat) {i : Nat} (q : i≤y) :
    let z := sample p y i
    zero z=decide (i=y) ∧ (∀ v,zero (Growth.replace z 5 v)=v) ∧
      (i=y → stop z=send (phase i) ∧ ∀ v,stop (Growth.replace z 4 v)=v) := by
  obtain ⟨a,b,c,d⟩ := contactPins p y q
  have first (z : Row) : zero z= !localRule (z 5) (z 6) (z 7) := rfl
  have last (z : Row) : stop z= !localRule (z 4) (z 5) (z 6) := rfl
  dsimp only
  refine ⟨by simp [first,b,c,d,localRule],by simp [first,Growth.replace,c,d,localRule],?_⟩
  rintro rfl
  simp [last,Growth.replace,a,b,localRule]

theorem jointly (p y : Nat) :
    ¬detector.eventually (Cancel.seed p p) ∧ ¬detector.eventually (feed p y) ∧
    (detector.eventually (board p p y) ↔ stop (sample p y y)=true) := by
  rw [verdict,(raw p y (Nat.le_refl y)).2.2 rfl |>.1]
  simp [silent,alone]

theorem enter (p y : Nat) (q : send (phase y)=false) :
    Visit (Beacon.small 1) (run (board p p y) (finish p y+10)) := by
  have f := heldAfter (renewed p y q) (by decide) 8
  have h : Held (run (board p p y) (finish p y+8)) 3 := by
    rw [run_add];exact f
  refine ⟨run (board p p y) (finish p y+8),2,persist h,rfl,?_⟩
  rw [←run_add,show finish p y+8+2=finish p y+10 by omega]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
