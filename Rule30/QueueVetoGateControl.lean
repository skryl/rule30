import Rule30.QueueVetoGateSet

/-! Classify the effect of clearing the warning cell. Fourteen
admissible strips reduce to three immediate outcomes. -/
namespace Rule30.QueueVeto.Gate
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink Ancestry
variable {x : Row} {b : Int} {p t z : Nat}

private theorem table : ∀ v∈words, v.testBit 4=true ∧
    (v.testBit 2=false ↔ v=0x7a) ∧
    inspect (fun _ y => y.testBit 0 == (v.testBit 2 && v.testBit 3))
      8 3 (v &&& 0x1ef)=true := by decide +kernel

theorem cut (m : Loaded x b 9 z) : Loaded (Eight.clear x b) b 9 (z &&& 0x1ef) := by
  constructor
  · intro i
    rw [Eight.clear,if_neg (by omega),m.1]
  intro i hi
  have r : ∀ j : Fin 9, (0x1ef:Nat).testBit j.val=decide (j.val≠4) := by decide
  rw [Eight.clear,Nat.testBit_and,r ⟨i,hi⟩,m.2 _ hi]
  by_cases e : i=4
  · rw [if_pos (by omega)]; simp [e]
  simp [e,show b+1+↑i≠b+5 by omega]

private theorem outcome (m : Loaded x b 9 z) (r : z∈words) :
    Quiet (Eight.clear x b) b 8 ∧
    (First (Eight.clear x b) b 8 ↔ x (b+3)=true ∧ x (b+4)=true) := by
  obtain ⟨a,y,k,v⟩ := inspected (table z r).2.2 b
  have h := cut m
  have f := h.clean (by decide) a
  have q : Quiet (Eight.clear x b) b 8 := fun i l => (f.1 i l).2
  rw [beq_iff_eq] at k
  have low : run (Eight.clear x b) 8 b=false := f.2.current
  refine ⟨q,?_⟩
  unfold Quiet at q
  rw [First,and_iff_left q,hit,low,and_iff_right rfl,h.replay _ _ (by omega),v,top,k,
    Bool.and_eq_true,m.2 _ (by decide),m.2 _ (by decide),
    show b+1+↑(2:Nat)=b+3 by omega,show b+1+↑(3:Nat)=b+4 by omega]

def Response (x : Row) (b : Int) :=
  x (b+5)=true ∧ Quiet (Eight.clear x b) b 8 ∧
  (First (Eight.clear x b) b 8 ↔ x (b+3)=true ∧ x (b+4)=true) ∧
  (x (b+3)=false → Has x (b+1) 9 0x7a ∧ Off (Eight.clear x b) b)

theorem classify (l : Lower x b p) (f : First x b (t+8)) (d : 8≤t) :
    Response (run x t) b := by
  obtain ⟨m,v,g,w⟩ := accepted l f d
  have a := outcome ⟨m,w⟩ g
  obtain ⟨u,r,_⟩ := table v g
  refine ⟨?_,a.1,a.2,?_⟩
  · rw [show b+5=b+1+↑(4:Nat) by omega,←w 4 (by decide),u]
  intro z
  rw [show b+3=b+1+↑(2:Nat) by omega,←w 2 (by decide)] at z
  obtain rfl := r.mp z
  exact ⟨w,silent (cut ⟨m,w⟩)⟩

end Rule30.QueueVeto.Gate
