import Rule30.DoubleRouteAlarmEdit

/-!
One fixed detector on the Toffoli two-counter orbit implements four
programs. The two data bits choose independently whether the less-than
and greater-than branches should halt. When selected, a branch gives
one match across the entire infinite trajectory. Flipping only the
target written at +65 prevents that match.
-/
namespace Rule30.Double.Route.Toffoli.Alarm

def accepts (w d : Bool) (i j : Nat) : Prop :=
  (i<j ∧ d=true) ∨ (j<i ∧ w=true)

def due (w d : Bool) (i j t : Nat) : Prop :=
  (i<j ∧ d=true ∧ t=firstTick i j+(if w then 188 else 146)) ∨
  (j<i ∧ w=true ∧ t=firstTick i j+(if d then 169 else 133))

variable (w d : Bool) (i j : Nat)

private theorem range {t : Nat} (h : due w d i j t) :
    i≠j ∧ firstTick i j+133≤t ∧ t≤firstTick i j+188 ∧
    t+56≤lastTick i j ∧ t≠firstTick i j+137 := by
  unfold due firstTick lastTick at *
  cases w <;> cases d <;> simp at h <;> omega



theorem exactly (t : Nat) :
    detector.fires (run (row w d i j) t) ↔ due w d i j t := by
  by_cases a : t≤firstTick i j
  · exact iff_of_false (before_first w d i j t a)
      (fun h => by have := range w d i j h;omega)
  by_cases b : lastTick i j≤t+55
  · exact iff_of_false (late w d i j t b) (fun h => by have := range w d i j h;omega)
  obtain ⟨k,rfl⟩ : ∃ k, t=firstTick i j+k := ⟨t-firstTick i j,by omega⟩
  have ne : i≠j := by unfold firstTick lastTick at *;omega
  have e : run (row w d i j) (firstTick i j)=report w d i j := arrives w d i j
  rw [run_add,e,gap (strip w d i j) (nonjoint i j ne) k
    (fun z u l => gap_low w d i j u (by omega))]
  by_cases h : i<j
  · have f : tag i j=1 := if_pos (by omega)
    rw [f]
    cases w <;> cases d <;> simp [delay,due,h,Nat.not_lt.mpr (Nat.le_of_lt h)] <;> omega
  have u : j<i := by omega
  have f : tag i j=2 := by simp [tag,show ¬(i:Int)<j by omega,show (j:Int)<i by omega]
  rw [f]
  cases w <;> cases d <;> simp [delay,due,h,u] <;> omega

theorem halts : detector.eventually (row w d i j) ↔ accepts w d i j := by
  constructor
  · rintro ⟨t,h⟩
    rcases (exactly w d i j t).mp h with ⟨l,e,_⟩|⟨l,e,_⟩
    · exact Or.inl ⟨l,e⟩
    exact Or.inr ⟨l,e⟩
  rintro (⟨l,e⟩|⟨l,e⟩)
  · exact ⟨_,(exactly w d i j _).mpr (Or.inl ⟨l,e,rfl⟩)⟩
  exact ⟨_,(exactly w d i j _).mpr (Or.inr ⟨l,e,rfl⟩)⟩

theorem unique {s t : Nat} (a : detector.fires (run (row w d i j) s))
    (b : detector.fires (run (row w d i j) t)) : s=t := by
  have u := (exactly w d i j s).mp a
  have v := (exactly w d i j t).mp b
  unfold due at *
  omega

/-- Changing one written cell, long before any possible report,
removes every originally scheduled firing at its actual time. -/
theorem sensitive {t : Nat} (hit : detector.fires (run (row w d i j) t)) :
    let k := firstTick i j+65
    let y := run (row w d i j) k
    k<t ∧ ¬detector.fires (run (put y 71 (!(y 71))) (t-k)) := by
  obtain ⟨ne,a,_,l,g⟩ := range w d i j ((exactly w d i j t).mp hit)
  have e : run (row w d i j) (firstTick i j)=report w d i j := arrives w d i j
  dsimp only
  rw [run_add,e]
  have f := altered (strip w d i j) (nonjoint i j ne) (t-(firstTick i j+65))
    (fun z u v => gap_low w d i j u (by omega))
  exact ⟨by omega,fun fire => by have := (f.mp fire).2.2.2;omega⟩

/-- With W=1 and D=0 the value in the single receiving cell selects
which strict order will halt. There is no other change to the row. -/
def choose (i j : Nat) (u : Bool) :=
  put (run (row true false i j) (firstTick i j+65)) 71 u

theorem steer (u : Bool) (t : Nat) :
    detector.fires (run (choose i j u) t) ↔
      (u=false ∧ j<i ∧ t=68) ∨ (u=true ∧ i<j ∧ t=72) := by
  let x := report true false i j
  have f : run (row true false i j) (firstTick i j)=x := arrives ..
  have a : run x 65 71=decide (i=j) := by
    unfold x
    simp [(outputs true false i j).new];omega
  have natural : detector.fires (run (run x 65) t) ↔ j<i ∧ t=68 := by
    rw [← f,← run_add,← run_add,exactly]
    simp [due];omega
  rw [choose,run_add,f]
  by_cases e : u=run x 65 71
  · rw [e,put_same,natural,a]
    by_cases b : i=j <;> simp [b]
  have g : u=(!run x 65 71) := by revert e;cases u <;> cases run x 65 71 <;> decide
  have alt : detector.fires (run (put (run x 65) 71 (!(run x 65 71))) t) ↔
      i<j ∧ t=72 := by
    change detector.fires (run (edit (report true false i j)) t) ↔ _
    rw [edited]
    simp
  rw [g,alt,a]
  by_cases b : i=j <;> simp [b]

theorem selective (u : Bool) :
    detector.eventually (choose i j u) ↔ if u then i<j else j<i := by
  unfold Detector.eventually
  simp only [steer]
  cases u <;> simp

end Rule30.Double.Route.Toffoli.Alarm
