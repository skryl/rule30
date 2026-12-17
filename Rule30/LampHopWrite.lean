import Rule30.LampHopPlan

/-!
One-cell assignments are diagnostic only. On either choice the
entire row rejoins a valid eight-tick clock at the next boundary.
-/
namespace Rule30.Quick.LampHop
open LampTwice (Output)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def set (u : Row) (j : Int) (b : Bool) : Row := fun i => if i=j then b else u i

theorem keep (u : Row) (j : Int) : set u j (u j)=u := by
  funext i
  rw [set]
  split
  · next a => rw [a]
  rfl

theorem different (u : Row) (j : Int) (b : Bool) (p : u j≠b) :
    set u j b=LampLoop.alter j u := by
  have q : b=(!u j) := by cases b <;> cases h : u j <;> simp_all
  funext i
  rw [set,LampLoop.alter,q]

variable {x t k : Nat} {b : Bool}

theorem atBit (h : Ready x) (l : t<8) (k : Nat) :
    run (row x) t (1+↑k)=bit x t k := by
  rw [h.partial t (by omega),right];rfl

theorem global (h : Ready x) (t k : Nat) :
    run (row x) t (1+↑k)=bit (go x (t/8)) (t%8) k := by
  have a := h.phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at a
  rw [a,right,go_eq];rfl

theorem write (h : Ready x) (l : t<8) (c : safe x t k b) :
    run (set (run (row x) t) (1+↑k) b) (8-t)=row (stored x t k b) := by
  rw [stored]
  split
  · next q =>
    rw [show b=run (row x) t (1+↑k) by rw [atBit h l,q],keep,
      ←run_add,show t+(8-t)=8 by omega,h.pass]
  next q =>
    rw [different _ _ _ (by rw [atBit h l];exact q)]
    exact LampFifth.pass h k (by omega) (c.resolve_left q)

theorem start (h : Ready x) (s : LampMiss.slot t) (e : accepts x t) (b : Bool) :
    Output (LampMiss.atGate (row x) t b) (b=true) := by
  have l : t<8 := by unfold LampMiss.slot at s;omega
  obtain ⟨p,a,r⟩ := e b
  have g : (gate true).fires (LampMiss.atGate (row x) t b) := by
    by_cases q : bit x t 4=b
    · rw [stored,if_pos q] at a
      have f : b=run (row x) t 5 := q.symm.trans (atBit h l 4).symm
      rw [LampMiss.atGate,LampMiss.put,f,LampTwice.unchanged,←run_add,
        show t+(7-t)=7 by omega]
      exact (h.gates true 0 7 (by decide)).mpr ⟨rfl,a.2⟩
    rw [stored,if_neg q] at a
    have f : run (row x) t 5≠b := fun k => q ((atBit h l 4).symm.trans k)
    rw [LampMiss.atGate,LampMiss.put,LampTwice.changed _ _ f]
    exact ((LampFifth.first_iff h 4 (by omega)).mpr
      ⟨p.resolve_left q,(Bool.and_eq_true _ _).mpr ⟨a.2,a.1.1.trans a.2⟩⟩).1
  have f := write h l p
  rw [show 8-t=7-t+1 by omega,run] at f
  exact (LampTwice.output g f a).iff (by rw [r])

/-- A physical command already written to site five. Its value
gives the low alarm. Assigning either bit produces the corresponding
branch from the same command row. -/
structure Command (u : Row) (t : Nat) (v : Bool) : Prop where
  value : u 5=v
  slot : LampMiss.socket u t
  actual : Output (run u (7-t)) (v=true)
  table : ∀ a, Output (LampMiss.probe u t a) (a=true)

theorem command (h : Ready x) (s : LampMiss.slot t) (e : accepts x t)
    (f : bit x t 4=b) : Command (run (row x) t) t b := by
  have l : t<8 := by unfold LampMiss.slot at s;omega
  have p : run (row x) t 5=b := (atBit h l 4).trans f
  have z := start h s e b
  rw [LampMiss.atGate,LampMiss.put,←p,LampTwice.unchanged,p] at z
  exact ⟨p,(LampMiss.test h s).mpr (start h s e),z,start h s e⟩

end Rule30.Quick.LampHop
