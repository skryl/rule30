import Rule30.GridRevisitClockRailEightEnd

/-! At site −6 the eight successive bits 01101101 give an all-time
test for a live unbounded count. Selection of a sample date by the
observer is unnecessary. The same closed row also admits a separate
two-sample test with a longer delay. -/
namespace Rule30.Grid.Revisit.ClockRail.Eight
open Cap (Layout Line close)
open Machine (Safe value Cmd)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12500

variable {k i s n d p r t j l c z : Nat} {y : Row} {b : Bool} {u : List Cmd}

theorem pass (a : Layout s n d p r k c) (g : Line y s n d p i false)
    (e : c=i+218*j+44) :
    hit (close y p r) (-6) (r-1913-10695*j) := by
  have v := a.edge
  have f := a.due
  have w := a.stock
  let m := k-15*j-3
  have time : r-1913-10695*j=d+date i false m := by
    simp only [date,speed,Bool.false_eq_true,if_false,m];omega
  have alarm := aligned (k:=m) g.run 6 (by simp only [date,speed,Bool.false_eq_true,if_false,m];omega)
  intro q l
  rw [Cap.front p (by omega),time]
  exact alarm q l

theorem early (h : Safe 0 u) (e : c=l*value 0 u+218*j+44) :
    hit (Pair.board l c u false) (-6) (Pair.finish (l*u.length) c-1913-10695*j) := by
  rw [Pair.board,Pair.base,Pair.size]
  exact pass (Pair.layout _ _) (Pair.delivers h l c false) e

theorem inhibited (a : Layout s n d p r k c) (g : Line y s n d p i b)
    (v : c+34≤i ∨ b=true) :
    ¬rings (close y p r) (-6) :=
  endQuiet ⟨by have := a.phase;have := a.due;omega,
    fun t u j _ w => a.clock g v t u j w⟩

theorem late (h : Safe 0 u) (v : c+34≤l*value 0 u ∨ b=true) :
    ¬rings (Pair.board l c u b) (-6) := by
  rw [Pair.board,Pair.base,Pair.size]
  exact inhibited (Pair.layout _ _) (Pair.delivers h l c b) v

theorem test (h : Safe 0 u) (z : Nat) (b : Bool) :
    rings (Pair.board 218 (218*z+44) u b) (-6) ↔ b=false ∧ value 0 u≤z := by
  constructor
  · intro e
    have g : ¬(218*z+44+34≤218*value 0 u ∨ b=true) := fun v => late h v e
    cases b <;> simp at * <;> omega
  rintro ⟨rfl,v⟩
  exact ⟨_,early (j:=z-value 0 u) h (by omega)⟩

theorem zero (h : Safe 0 u) (b : Bool) :
    rings (Pair.board 78 44 u b) (-6) ↔ b=false ∧ value 0 u=0 := by
  constructor
  · intro e
    have g : ¬(44+34≤78*value 0 u ∨ b=true) := fun v => late h v e
    cases b <;> simp at * <;> omega
  rintro ⟨rfl,v⟩
  exact ⟨_,early (j:=0) h (by omega)⟩

theorem neighbor (k : Nat) (h : 0<k) (a b : Bool) :
    rings (Trigger.input k a b) 0 ↔ (a || b)=true := by
  by_cases g : (a || b)=true
  · have x := Trigger.supply k a b (a && b) g
    rw [Trigger.ordinary,Trigger.stage] at x
    have e := aligned (k:=Trigger.blocks k (a && b)) x 0 (by
      cases a && b <;> simp [Trigger.origin,Trigger.blocks,date,speed] <;> omega)
    refine iff_of_true ⟨27+(15+date 0 (a && b) (Trigger.blocks k (a && b))),?_⟩ g
    intro t l;rw [Nat.add_assoc,run_add];exact e _ l
  have a0 : a=false := by cases a <;> simp_all
  have b0 : b=false := by cases b <;> simp_all
  rw [a0,b0,Trigger.untouched]
  refine iff_of_false ?_ (by decide)
  rintro ⟨t,z⟩
  apply silent (0-↑(Trigger.origin k)+46)
  refine ⟨3+t,?_⟩
  intro q l
  have e := z q l
  rw [Trigger.translated,←Nat.add_assoc] at e
  exact e

end Rule30.Grid.Revisit.ClockRail.Eight
