import Rule30.BobbinHingeOrbit

/-! A single simulation on the original five-rule program for all
tables, widths and inputs, with the real launch parse in its relation. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

def Rel (s : CTS.Config source) (z : Row) :=
  ∃ (p : Test) (x : Word) (i : Nat),active p x i ∧ s=actual p x i ∧
    z=now p x i ∧ ∀ j v,parsed p x i z j v ↔ i=j ∧ v=s.tape

variable (p : Test) (x : Word) {i : Nat}
variable {s : CTS.Config source} {z : Row}

theorem related (q : active p x i) : Rel (actual p x i) (now p x i) :=
  ⟨p,x,i,q,rfl,rfl,unique p x q⟩

theorem within (q : p.accept x=true) (e : active p x i) : time p x i<due p x := by
  obtain ⟨k,a,b,_,_,h⟩ := completion p x q
  rcases Nat.lt_trichotomy i k with c|c|c
  · exact Nat.lt_trans (earlier _ _ a c) h
  · rw [c];exact h
  exact (e _ c b).elim

theorem ends (r : Rel s z) (q : CTS.halted s) : Watched.alarm.eventually z := by
  obtain ⟨g,v,j,m,tape,place,_⟩ := r
  rw [tape] at q
  rw [place]
  have e := g.correct v j q
  refine ⟨due g v-time g v j,?_⟩
  rw [now,←run_add,Nat.add_sub_of_le (Nat.le_of_lt (within _ _ e m))]
  exact (report g v e).1

theorem advances (r : Rel s z) (q : ¬CTS.halted s) :
    ∃ k : Nat,0<k ∧ Rel (CTS.next s) (run z k) ∧
      ∀ t,t<k → ¬Watched.alarm.fires (run z t) := by
  obtain ⟨g,v,j,m,tape,place,_⟩ := r
  rw [tape] at q
  rw [place]
  rw [tape]
  have a : active g v (j+1) := by
    intro k y
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ y) with rfl|k
    · exact q
    exact m _ k
  have e := earlier _ _ a (Nat.lt_succ_self _)
  refine ⟨time g v (j+1)-time g v j,by omega,?_,?_⟩
  · rw [now,←run_add,Nat.add_sub_of_le (Nat.le_of_lt e)]
    have t := related g v a
    rw [actual,Queue.Flare.Focus.Path.successor] at t
    exact t
  intro t y
  rw [now,←run_add]
  cases h : g.accept v
  · exact quiet _ _ h _
  have := within g v h a
  exact prior _ _ _ (by omega)

def simulation := (⟨Rel,ends,advances⟩ : Simulation (@CTS.next source) CTS.halted Watched.alarm)

theorem begins : simulation.Rel (CTS.initial source (p.input x)) (row p x) := by
  have g := related p x (before _ _ (Nat.zero_le _))
  rw [starts] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Hinge
