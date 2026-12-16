import Rule30.DoubleTapePentRadixThreeRead

/-! A single-cell intervention on an otherwise permanently quiet
station. On a 111 word all three contacts are high. Clearing the
first changes both subsequent contacts and gives an immediate zero
return. Clearing either later contact gives a zero one turn later. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Three.Example
open Hub (replace)
open Station (maps)

def allHigh (i : Value) := decide (i=3)
def check : Plan := ⟨allHigh,allHigh,allHigh⟩
def program : Station.Program := fun _ => check.control

variable {x : Row} {i : Value} {n : Nat}

theorem periodic : Station.Repeats program 0 1 := ⟨by decide,fun _ _ => rfl⟩

theorem state_eq (n k : Nat) (i : Value) :
    state (maps program) n i (k+1)=if i=3 then 3 else 4 := by
  have h (j : Value) : check.next j=if j=3 then 3 else 4 := by decide +revert +kernel
  induction k with
  | zero => exact h i
  | succ k ih =>
    rw [state,ih]
    change check.next _=_
    rw [h]
    split <;> decide

theorem high (n k : Nat) : state (maps program) n 3 k=3 := by
  cases k with
  | zero => rfl
  | succ k => exact state_eq n k 3

theorem quiet (g : Station.Ready x program 0 3) (t : Nat) :
    ¬detector.fires (run x t) ∧ ¬found x t ∧ run x (t+period) sensor=run x t sensor := by
  refine ⟨?_,?_,?_⟩
  · simp [g.spatial,high]
  · simp [g.vertical,high]
  simpa only [Nat.mul_one] using g.forever periodic (by simp [high]) t

theorem report (g : Station.Ready x program n i) (u : i≠3) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=anchor k ∧ (k=0 → i=4) := by
  rw [g.spatial]
  apply exists_congr
  intro k
  cases k with
  | zero => simp [state]
  | succ k => simp [state_eq,u]

theorem writes (g : Station.Ready x program n 3) :
    Reads x true true true ∧
    slotB x false 2372=false ∧ slotC x false false 1184=false ∧
    slotC x true false 1184=false := by
  have r := ready (q:=check) g rfl
  exact ⟨r.pins,(r.second false).value,(r.third false false).value,(r.third true false).value⟩

theorem changeA (g : Station.Ready x program n 3) :
    Station.Ready (run (replace (run x 61839) 3560 false) 7698) program (n+1) 4 := by
  have r := ready (q:=check) g rfl
  have a := (rewrite (q:=check) g rfl false false false).1
  have h : replace (slotC x false false) 1184 false=slotC x false false :=
    (r.third false false).same
  have k : replace (slotB x false) 2372 false=slotB x false := (r.second false).same
  rwa [write,h,slotC,k,slotB,←run_add,←run_add] at a

theorem changeB (g : Station.Ready x program n 3) :
    Station.Ready (run (replace (run x 64413) 2372 false) 5124) program (n+1) 0 := by
  have r := ready (q:=check) g rfl
  have a := (rewrite (q:=check) g rfl true false false).1
  have h : replace (slotC x true false) 1184 false=slotC x true false :=
    (r.third true false).same
  have k : slotB x true=run x 64413 := r.uneditedB
  rwa [write,h,slotC,k,←run_add] at a

theorem changeC (g : Station.Ready x program n 3) :
    Station.Ready (run (replace (run x 66987) 1184 false) 2550) program (n+1) 2 := by
  have r := ready (q:=check) g rfl
  have a := (rewrite (q:=check) g rfl true true false).1
  have k : slotC x true true=run x 66987 := r.uneditedC
  rwa [write,k] at a

theorem triple (g : Station.Ready x program 0 3) (k : Nat) :
    let z := orbit x k
    Reads z true true true ∧
    detector.fires (run (replace (run z 61839) 3560 false) (7698+965)) ∧
    detector.fires (run (replace (run z 64413) 2372 false) (5124+period+965)) ∧
    detector.fires (run (replace (run z 66987) 1184 false) (2550+period+965)) := by
  have h := g.after k
  rw [high] at h
  dsimp only
  rw [run_add _ 7698, Nat.add_assoc 5124,run_add _ 5124,
    Nat.add_assoc 2550,run_add _ 2550]
  exact ⟨(writes h).1,(report (changeA h) (by decide) _).2 ⟨0,rfl,fun _ => rfl⟩,
    (report (changeB h) (by decide) _).2 ⟨1,rfl,by decide⟩,
    (report (changeC h) (by decide) _).2 ⟨1,rfl,by decide⟩⟩

end Rule30.HiddenTile.Holly.Home.Radix.Three.Example
