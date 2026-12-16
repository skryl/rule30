import Rule30.BobbinWeftOrbit

/-! A single simulation on the original five-rule program for all
tables, widths and inputs, with the real launch parse in its relation. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

def Rel (s : CTS.Config source) (z : Row) :=
  ∃ (p : Task) (x y : Word) (i : Nat),active p x y i ∧ s=actual p x y i ∧
    z=now p x y i ∧ ∀ j v,parsed p x y i z j v ↔ i=j ∧ v=s.tape

variable (p : Task) (x y : Word) {i : Nat}
variable {s : CTS.Config source} {z : Row}

theorem related (q : active p x y i) : Rel (actual p x y i) (now p x y i) :=
  ⟨p,x,y,i,q,rfl,rfl,unique p x y q⟩

theorem within (q : p.accept x=true) (e : active p x y i) : time p x y i<due p x y := by
  rcases Nat.lt_trichotomy i (endAt p x.length y.length) with c|c|c
  · exact Nat.lt_trans (earlier _ _ _ (through _ _ _ (Nat.le_refl _)) c) (completion _ _ _ q)
  · rw [c];exact completion _ _ _ q
  exact (e _ c ((last _ _ _ _).mpr ⟨q,Nat.le_refl _⟩)).elim

theorem ends (r : Rel s z) (q : CTS.halted s) : Watched.alarm.eventually z := by
  obtain ⟨g,v,w,j,m,tape,place,_⟩ := r
  rw [tape] at q
  rw [place]
  have e := ((last g v w j).mp q).1
  refine ⟨due g v w-time g v w j,?_⟩
  rw [now,←run_add,Nat.add_sub_of_le (Nat.le_of_lt (within _ _ _ e m))]
  exact (report g v w e).1

theorem advances (r : Rel s z) (q : ¬CTS.halted s) :
    ∃ k : Nat,0<k ∧ Rel (CTS.next s) (run z k) ∧
      ∀ t,t<k → ¬Watched.alarm.fires (run z t) := by
  obtain ⟨g,v,w,j,m,tape,place,_⟩ := r
  rw [tape] at q
  rw [place]
  rw [tape]
  have a : active g v w (j+1) := by
    intro k y
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ y) with rfl|k
    · exact q
    exact m _ k
  have e := earlier _ _ _ a (Nat.lt_succ_self _)
  refine ⟨time g v w (j+1)-time g v w j,by omega,?_,?_⟩
  · rw [now,←run_add,Nat.add_sub_of_le (Nat.le_of_lt e)]
    have t := related g v w a
    rw [actual,Queue.Flare.Focus.Path.successor] at t
    exact t
  intro t y
  rw [now,←run_add]
  cases h : g.accept v
  · exact quiet _ _ _ h _
  have := within g v w h a
  exact prior _ _ _ _ (by omega)

def simulation := (⟨Rel,ends,advances⟩ : Simulation (@CTS.next source) CTS.halted Watched.alarm)

theorem begins : simulation.Rel (CTS.initial source (seed p x y)) (row p x y) := by
  have g := related p x y (through _ _ _ (Nat.zero_le _))
  rw [starts] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Weft
