import Rule30.HiddenTileHollySimulation

/-! One six-rule cycle and all eight representable tapes. Four inputs
halt. The other four visit every nonempty tape on a common orbit. -/
namespace Rule30.HiddenTile.Holly.Home.Queue.Six
open Ivy.Fifo (line takeOne)

def program : CTS.Program :=
  ⟨6,by decide,fun i => [[],[false,true],[],[false,true,true],[false,false,true],[true,true]][i.val]!⟩

abbrev Index := Fin 15
def slot (k : Nat) : Index :=
  ⟨if k<3 then k else 3+(k-3)%12,by split <;> omega⟩
def next (j : Index) : Index := ⟨if j.val=14 then 3 else j.val+1,by split <;> omega⟩
def stateTable (i : Value) (j : Index) : Value := [
  [0,4,4,4,4,4,4,4,4,4,4,4,4,4,4],
  [1,6,0,4,4,4,4,4,4,4,4,4,4,4,4],
  [2,0,6,0,7,2,3,2,1,6,0,5,6,0,6],
  [3,2,1,6,0,5,6,0,6,0,7,2,3,2,1],
  [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],
  [5,6,0,4,4,4,4,4,4,4,4,4,4,4,4],
  [6,0,6,0,7,2,3,2,1,6,0,5,6,0,6],
  [7,2,1,6,0,5,6,0,6,0,7,2,3,2,1]][i.val]![j.val]!
def stop (i : Value) : Option Nat := [some 1,some 3,none,none,some 0,some 3,none,none][i.val]!
def ended (i : Value) (k : Nat) :=
  match stop i with
  | some d => decide (d≤k)
  | none => false

theorem slot.succ (k : Nat) : slot (k+1)=next (slot k) := by
  apply Fin.ext
  simp only [slot,next]
  split <;> split <;> split <;> omega

theorem rule (k : Nat) :
    Ivy.Fifo.table program k=Ivy.Fifo.table program (slot k).val := by
  apply congrArg program.rules
  apply Fin.ext
  change k%6=(slot k).val%6
  simp only [slot]
  split <;> omega

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

private theorem starts : ∀i : Value,stateTable i (slot 0)=i := by decide +kernel

private theorem valid : ∀i : Value,∀j : Index,
    takeOne (Ivy.Fifo.table program j.val) (tape (stateTable i j))=tape (stateTable i (next j)) := by
  decide +kernel

private theorem checkStop : ∀i : Value,∀j : Index,
    tape (stateTable i j)=[] ↔ ended i j.val=true := by decide +kernel

theorem follows (i : Value) (k : Nat) :
    line program (tape i) k=tape (stateTable i (slot k)) := by
  induction k with
  | zero => rw [starts];rfl
  | succ k ih => rw [Ivy.Fifo.tick,ih,rule,slot.succ,valid]

theorem fitsAll (i : Value) : Fits program (tape i) := by
  intro k
  rw [fits,follows,tape.round]

theorem empty (i : Value) (k : Nat) :
    line program (tape i) k=[] ↔ ended i k=true := by
  rw [follows,checkStop]
  have a : ∀u : Value,stop u=none ∨ stop u=some 0 ∨ stop u=some 1 ∨ stop u=some 3 :=
    by decide +kernel
  simp only [ended,slot]
  rcases a i with h|h|h|h <;> rw [h] <;> simp only [decide_eq_true_eq] <;> split <;> omega

def witness (i v : Value) : Fin 12 :=
  if i=2 ∨ i=6 then [0,5,2,3,0,8,6,1][v.val]! else [1,11,8,9,0,2,0,7][v.val]!

theorem visits (i : Value) (g : stop i=none) (v : Value) (r : v≠4) :
    ∃j : Fin 12,line program (tape i) (3+j.val)=tape v := by
  have a : ∀u w : Value,stop u=none → w≠4 →
      stateTable u (slot (3+(witness u w).val))=w := by decide +kernel
  exact ⟨witness i v,by rw [follows,a i v g r]⟩

theorem experiment :
    ∃e : Encoding,∀i : Value,
      Loaded (e.row (tape i)) program (tape i) ∧
      (∀t,detector.fires (run (e.row (tape i)) t) ↔ ∃k,t=anchor k ∧ ended i k=true) ∧
      (stop i=none → ∀t,run (e.row (tape i)) (t+417222) sensor=run (e.row (tape i)) t sensor) := by
  obtain ⟨e,h⟩ := installation program
  refine ⟨e,fun i => ⟨h _,fun t => ?_,fun a => ?_⟩⟩
  · rw [(h _).spatial (fitsAll i)]
    apply exists_congr
    intro k
    rw [empty]
  apply (h _).forever (fitsAll i)
  intro k
  simp [empty,ended,a]

end Rule30.HiddenTile.Holly.Home.Queue.Six
