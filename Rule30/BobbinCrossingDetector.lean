import Rule30.BobbinCrossingInstall

/-! The stationary word 011 is excluded at every earlier tick and throughout the silent lock. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Crossing
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Pin (rate top pattern header input live elapsed time returnDate)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {w : Word} {a b : Bool} {i j k m n p r s t : Nat}

def alarm : Detector := ⟨0,[false,true,true],by decide⟩
def reports (z : Nat → Row) (d : Nat) :=
  alarm.fires (z d) ∧ ∀ t,t<d → ¬alarm.fires (z t)

theorem fires (x : Row) :
    alarm.fires x ↔ x 0=false ∧ x 1=true ∧ x 2=true := by
  constructor
  · exact fun h => ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩⟩
  intro h j
  have e : j=⟨0,by decide⟩ ∨ j=⟨1,by decide⟩ ∨ j=⟨2,by decide⟩ := by
    obtain ⟨j,u⟩ := j
    change j<3 at u
    simp only [Fin.mk.injEq]
    omega
  rcases e with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  exact h.2.2

theorem stillBlank (n : Nat) (a b : Bool) (t : Nat) (i : Int)
    (h : 37-↑(due n)+↑t<i) : run (row n a b) t i=false := by
  induction t generalizing i with
  | zero => exact blank _ _ _ _ (by omega)
  | succ t ih =>
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem finalWindow (n : Nat) (a b : Bool) (l : s≤37) (q : t+s=due n) (j : Nat) :
    run (row n a b) t (↑j)=(walk (bits a b) (154-s)).testBit (s+j) := by
  have e : t=opening n+(154-s) := by unfold due at q;omega
  have m : Top (frame (load n a b) t) pin (walk (bits a b) (154-s)) := by
    rw [e,Ruler.add,prepared]
    exact (stageTop a b).run _
  rw [←physical] at m
  have u := m (s+j)
  rw [view,show point n t (pin+↑(s+j:Nat))=↑j by unfold point base;omega] at u
  exact u

theorem prior (n : Nat) (a b : Bool) (h : t<due n) :
    ¬alarm.fires (run (row n a b) t) := by
  rw [fires]
  by_cases u : t+37<due n
  · intro f
    exact Bool.false_ne_true ((stillBlank n a b t 1 (by omega)).symm.trans f.2.1)
  let s := due n-t
  have l : s≤37 := by unfold s;omega
  have r := finalWindow n a b l (show t+s=due n by unfold s;omega)
  intro f
  exact past a b ⟨s,by omega⟩ (by simp only;unfold s;omega)
    ⟨(r 0).symm.trans f.1,(r 1).symm.trans f.2.1,(r 2).symm.trans f.2.2⟩

theorem finalCells (n : Nat) (a b : Bool) :
    let z := run (row n a b) (due n)
    z 0=(a && b) ∧ z 1=true ∧ z 2=true := by
  have r := finalWindow n a b (show 0≤37 by decide) (show due n+0=due n by rfl)
  obtain ⟨u,v,w⟩ := output a b
  exact ⟨(r 0).trans u,(r 1).trans v,(r 2).trans w⟩

theorem quiet (n t : Nat) : ¬alarm.fires (run (row n true true) t) := by
  by_cases h : t<due n
  · exact prior _ _ _ h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  have r := (Reach.locked (silent (n:=n)) m).step.1
  rw [←run_add] at r
  rw [fires,row,Copper.translate,Copper.translate,Int.add_zero]
  exact fun p => r ⟨p.1,p.2.1⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
