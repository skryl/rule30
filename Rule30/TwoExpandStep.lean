import Rule30.TwoExpand

/-! One to three expansion events implement a source instruction.
All intermediate labels run, including the recovery path on a
zero exit. Every decrement instruction consumes one extra factor 5. -/
namespace Rule30.Two.Expand
variable {Q : Type} {p : Q → Instr Q} {c : Config Q} {d : Detector}

theorem legal (p : Q → Instr Q) (c : Config Q) (k : Nat) :
    done (table p) (encode c k) ↔ stopped p c := by
  simp only [done,encode,table,stopped]
  cases p c.pc <;> simp

theorem growing {s : State Q} (a : Q → Order Q) (v : ¬done a s) (l : 0<s.2) :
    3*s.2≤2*(tick a s).2 ∧ (tick a s).2≤2*s.2 ∧ s.2<(tick a s).2 := by
  cases e : a s.1 <;> simp only [tick,e,Order.apply,done] at * <;>
    (try split) <;> simp_all <;> omega

theorem charges (p : Q → Instr Q) (c : Config Q) : cost p c≤3 ∧
    (0<cost p c ↔ ¬stopped p c) ∧ spent p c≤1 := by
  cases e : p c.pc <;> simp [cost,stopped,spent,e] <;> split <;> decide

theorem double (x y k : Nat) : 2*number x y k=number (x+1) y k := (xmore _ _ _).symm

theorem action (p : Q → Instr Q) (c : Config Q) (k : Nat) :
    iterateSource (tick (table p)) (encode c k) (cost p c)=
      encode (step p c) (k+spent p c) := by
  obtain ⟨q,x,y⟩ := c
  cases e : p q with
  | halt => simp [cost,e,iterateSource,step,spent]
  | incX a => simp [cost,e,iterateSource,tick,Order.apply,table,step,encode,spent,double]
  | incY a =>
    simp [cost,e,iterateSource,tick,Order.apply,table,step,encode,spent,double,even,change2]
  | decX a b =>
    cases x <;>
      simp [cost,e,iterateSource,tick,Order.apply,table,step,encode,spent,double,
        even,triple,change2,change3]
  | decY a b =>
    cases y <;>
      simp [cost,e,iterateSource,tick,Order.apply,table,step,encode,spent,double,
        even,triple,change2,change3]

theorem inside (p : Q → Instr Q) (c : Config Q) (k i : Nat) (l : i<cost p c) :
    ¬done (table p) (iterateSource (tick (table p)) (encode c k) i) := by
  have w := (charges p c).1
  match i with
  | 0 => exact fun h => (charges p c).2.1.mp l ((legal p c k).mp h)
  | 1 | 2 =>
    obtain ⟨q,x,y⟩ := c
    cases e : p q <;> by_cases u : x=0 <;> by_cases v : y=0 <;>
      simp [cost,e,u,v] at l <;>
      simp [iterateSource,tick,Order.apply,table,e,encode,done,double,even,triple,change2,u,v]
  | _+3 => omega

end Rule30.Two.Expand
