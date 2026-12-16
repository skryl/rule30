import Rule30.CopperPealSource

/-! A diagnostic at any of the four high slots changes site zero only. The register retains the reversed state for every later cycle. -/
namespace Rule30.Copper.Peal
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def flip (x : Row) : Row := fun i => if i=0 then !x i else x i
def later (r : Nat) : Program := fun j => program (r+1+j)
def Live (x : Row) (g : Bool) (j : Nat) := Station x program (j+1) (state g j)

private theorem pileEq (r d n : Nat) : pile (later r) d n=pile program (r+1+d) n := by
  induction n generalizing d with
  | zero => rw [pile,pile]
  | succ n ih => simp only [pile,ih,Nat.add_assoc]
                 rw [show later r d=program (r+1+d) from rfl,Nat.add_assoc]

theorem shifted {x : Row} {g : Bool} {j : Nat} (h : Live x g j) :
    Station x (later j) 0 (state g j) := by
  refine ⟨?_,h.2⟩
  intro i l
  rw [h.1 i l,supply,supply,if_pos l,if_pos l,pileEq,Nat.add_zero]

theorem replaced {x : Row} {g : Bool} {j : Nat} (h : Live x g j) (b : slots j) :
    Live (flip x) (!g) j := by
  obtain ⟨u,v,w⟩ := Register.cells h.2
  have t : flip x=assign x 0 (state (!g) j).a (state (!g) j).b (state (!g) j).c := by
    funext i
    by_cases m : i=0
    · subst i;rw [flip,if_pos rfl,u]
      cases g <;> simp [assign,state,code,readout,b,datum]
    by_cases k : i=1
    · subst i;rw [flip,if_neg m,v]
      cases g <;> simp [assign,state,code,readout,b,datum]
    by_cases l : i=2
    · subst i;rw [flip,if_neg m,w]
      cases g <;> simp [assign,state,code,readout,b,datum]
    simp [flip,assign,m,k,l]
  rw [t]
  exact Station.replace h _

theorem belongs (g : Bool) (j n : Nat) :
    (state g j).history (later j) 0 n=state g (j+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Register.history,ih,Nat.zero_add,later,show j+1+n=j+n+1 by omega,update,Nat.add_assoc]

theorem trajectory {x : Row} {g : Bool} {j : Nat} (h : Live x g j) (n : Nat) :
    run x (period*n) 0=true ↔ g=true ∧ slots (j+n) := by
  rw [(Register.cells ((shifted h).each n).2).1,belongs,raw]

theorem future {x : Row} {g : Bool} {j : Nat} (h : Live x g j) (t : Nat) :
    fires x t ↔ g=true ∧ ∃k,t=moment k ∧ (j+k+1)%40=39 := by
  rw [fires,(shifted h).detect]
  simp only [belongs,event,←Nat.add_assoc]
  exact ⟨fun ⟨k,a,b,c⟩ => ⟨b,k,a,c⟩,fun ⟨b,k,a,c⟩ => ⟨k,a,b,c⟩⟩

theorem reverse (a b c : Bool) (e : Row) (j : Nat) (u : slots j) :
    let x := run (seed a b c e) (contact j)
    (∀n,run (flip x) (period*n) 0=true ↔ (a && b && c)=false ∧ slots (j+n)) ∧
    (∀t,fires (flip x) t ↔ (a && b && c)=false ∧ ∃k,t=moment k ∧ (j+k+1)%40=39) := by
  have q := replaced (back a b c e j) u
  simp only [trajectory q,future q,Bool.not_eq_true']
  exact ⟨fun n => trivial,fun t => trivial⟩

end Rule30.Copper.Peal
