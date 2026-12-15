import Rule30.DoubleLiveRouteTripleCore

/-!
Each of the three logical inputs is writable independently with one
physical cell flip at its own phase. The edited row agrees everywhere
with the row of the alternative tape, hence for its complete future.
-/
namespace Rule30.Two.Grid.Triple
open Double.Live

def seed (a : Tape) (z : Row) : Row :=
  fun i => if i≤0 then west (level a) (-i).toNat 0 else z i

theorem fits_seed (a : Tape) (z : Row) : Fits (seed a z) a := by
  intro i
  rw [seed,if_pos (by omega),show (- -(↑i:Int)).toNat=i by omega]

variable {z w : Row} {a b : Tape}

private theorem patch (h : Fits z a) (f : Fits w b)
    (r : ∀ i>0, z i=w i) {t : Nat} (g : ∀ k, k≠t → level a k=level b k) :
    Route.write (run z (t+1)) (run w (t+1) 1)=run w (t+1) := by
  have past (k : Nat) (l : k≤t) : ∀ i>0, run z k i=run w k i := by
    induction k with
    | zero => exact r
    | succ k ih =>
      have e (i : Int) (p : i≥0) : run z k i=run w k i := by
        by_cases u : i=0
        · subst i;rw [h.emit,f.emit,g k (by omega)]
        exact ih (by omega) i (by omega)
      intro i u
      rw [run,run,Rule30.step,Rule30.step,e _ (by omega),e _ (by omega),e _ (by omega)]
  funext i
  rw [Route.write]
  split
  · subst i;rfl
  by_cases l : 0<i
  · have u := past _ (Nat.le_refl _)
    rw [run,run,Rule30.step,Rule30.step,u _ (by omega),u _ (by omega),u _ (by omega)]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -↑j := ⟨(-i).toNat,by omega⟩
  rw [h.west_at,f.west_at]
  exact west_congr _ _ _ _ _ (fun k _ => g _ (by omega))

inductive Pin | permit | left | right
def Pin.phase : Pin → Nat
  | .permit => 46
  | .left => 50
  | .right => 52

def Pin.toggle (pin : Pin) (u : Lane) : Lane :=
  match pin with
  | .permit => {u with permit := !u.permit}
  | .left => {u with left := !u.left}
  | .right => {u with right := !u.right}

def edit (a : Tape) (n : Nat) (pin : Pin) : Tape :=
  fun i => if i=n then pin.toggle (a n) else a i

def flip (z : Row) := Route.write z (!z 1)

private theorem differ (a : Tape) (n : Nat) (pin : Pin) (k : Nat)
    (e : k≠64*n+pin.phase-1) : level a k=level (edit a n pin) k := by
  by_cases u : k/64=n
  · simp only [level,edit,u,if_pos rfl]
    cases pin <;> simp only [Pin.phase] at e <;>
      unfold pulse <;> repeat' first | split | rfl | omega
  simp [level,edit,u]

theorem toggle {n : Nat} {pin : Pin} (h : Fits z a) (f : Fits w (edit a n pin))
    (r : ∀ i>0, z i=w i) :
    flip (run z (64*n+pin.phase))=run w (64*n+pin.phase) := by
  have u : (!run z (64*n+pin.phase) 1)=run w (64*n+pin.phase) 1 := by
    have i := h.gate n
    have j := f.gate n
    cases pin <;>
      simp only [Pin.phase,i.1,i.2.1,i.2.2.1,j.1,j.2.1,j.2.2.1,edit,if_pos rfl,Pin.toggle]
    all_goals cases (a n).permit <;> cases (a n).left <;> cases (a n).right <;> rfl
  have v := patch h f r (differ a n pin)
  rw [show 64*n+pin.phase-1+1=64*n+pin.phase by cases pin <;> simp [Pin.phase] <;> omega] at v
  rw [flip,u,v]

theorem Fits.flip_gate (h : Fits z a) (n : Nat) (pin : Pin) :
    run (flip (run z (64*n+pin.phase))) (55-pin.phase) 1=(pin.toggle (a n)).out := by
  let w := seed (edit a n pin) z
  have f : Fits w (edit a n pin) := fits_seed _ _
  have r : ∀ i>0, z i=w i := by intro i l;simp [w,seed,show ¬i≤0 by omega]
  rw [toggle h f r,← run_add,show 64*n+pin.phase+(55-pin.phase)=64*n+55 by
    cases pin <;> simp [Pin.phase] <;> omega,(f.gate n).2.2.2]
  simp [edit]

end Rule30.Two.Grid.Triple
