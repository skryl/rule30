import Rule30.DoubleLiveRouteMux

/-!
Each multiplexer pin can be toggled by one live cell flip. The
entire subsequent orbit equals that of the alternative pin tape.
-/
namespace Rule30.Two.Grid.Mux
open Double.Live

inductive Pin | x | y | yes | no
def Pin.phase : Pin → Nat
  | .y => 82
  | .x => 86
  | .yes => 90
  | .no => 92

def Pin.toggle (pin : Pin) (u : Cell) : Cell :=
  match pin with
  | .x => {u with x := !u.x}
  | .y => {u with y := !u.y}
  | .yes => {u with yes := !u.yes}
  | .no => {u with no := !u.no}

def edit (a : Tape) (n : Nat) (pin : Pin) : Tape :=
  fun i => if i=n then pin.toggle (a n) else a i

def edited (z : Row) (n : Nat) (pin : Pin) : Train := fun i =>
  if i<n then column z i
  else run (Triple.flip (run z (96*n+pin.phase))) (96*i+95-(96*n+pin.phase)) 3

variable {z w : Row} {a b : Tape} {n : Nat} {pin : Pin}

private theorem patch (h : Fits z a) (f : Fits w b)
    (r : ∀ i>0, z i=w i) {t : Nat} (g : ∀ k, k≠t → level a k=level b k)
    (u : (!level a t)=level b t) :
    Triple.flip (run z (t+1))=run w (t+1) := by
  have past (k : Nat) (l : k≤t) : ∀ i>0, run z k i=run w k i := by
    induction k with
    | zero => exact r
    | succ k ih =>
      have e (i : Int) (p : i≥0) : run z k i=run w k i := by
        by_cases v : i=0
        · subst i;rw [h.emit,f.emit,g k (by omega)]
        exact ih (by omega) i (by omega)
      intro i v
      rw [run,run,Rule30.step,Rule30.step,e _ (by omega),e _ (by omega),e _ (by omega)]
  funext i
  rw [Triple.flip,Route.write]
  have d := past _ (Nat.le_refl _)
  split
  · subst i
    change (!(run z t 0 ^^ (run z t 1 || run z t 2)))=
      (run w t 0 ^^ (run w t 1 || run w t 2))
    rw [d 1 (by decide),d 2 (by decide),h.emit,f.emit,← u]
    cases level a t <;> cases (run w t 1 || run w t 2) <;> rfl
  by_cases l : 0<i
  · rw [run,run,Rule30.step,Rule30.step,d _ (by omega),d _ (by omega),d _ (by omega)]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -↑j := ⟨(-i).toNat,by omega⟩
  rw [h.west_at,f.west_at]
  exact west_congr _ _ _ _ _ (fun k _ => g _ (by omega))

private theorem differ (a : Tape) (n : Nat) (pin : Pin) (k : Nat)
    (e : k≠96*n+pin.phase-1) : level a k=level (edit a n pin) k := by
  by_cases u : k/96=n
  · simp only [level,edit,u,if_pos rfl]
    cases pin <;> simp only [Pin.phase] at e <;>
      unfold pulse <;> repeat' first | split | rfl | omega
  simp [level,edit,u]

private theorem changed (a : Tape) (n : Nat) (pin : Pin) :
    (!level a (96*n+pin.phase-1))=level (edit a n pin) (96*n+pin.phase-1) := by
  have f : pin.phase-82≤14 := by cases pin <;> decide
  rw [show 96*n+pin.phase-1=96*n+81+(pin.phase-82) by
    cases pin <;> simp [Pin.phase] <;> omega,phase _ _ _ f,phase _ _ _ f]
  cases pin <;> simp [pulse,Pin.phase,edit,Pin.toggle]

theorem toggle (h : Fits z a) (f : Fits w (edit a n pin)) (r : ∀ i>0, z i=w i) :
    Triple.flip (run z (96*n+pin.phase))=run w (96*n+pin.phase) := by
  have u := patch h f r (differ a n pin) (changed a n pin)
  rw [show 96*n+pin.phase-1+1=96*n+pin.phase by cases pin <;> simp [Pin.phase] <;> omega] at u
  exact u

theorem Fits.edited (g : Fits z a) (n : Nat) (pin : Pin) (i : Nat) :
    Mux.edited z n pin i=(edit a n pin i).out := by
  let w : Row := fun j => if j≤0 then west (level (edit a n pin)) (-j).toNat 0 else z j
  have f : Fits w (edit a n pin) := by
    intro k
    simp [w]
  have r : ∀ i>0, z i=w i := by intro j l;simp [w,show ¬j≤0 by omega]
  by_cases l : i<n
  · rw [Mux.edited,if_pos l,edit,if_neg (show i≠n by omega)]
    exact (g.select i).2
  rw [Mux.edited,if_neg l,toggle g f r,← run_add,
    show 96*n+pin.phase+(96*i+95-(96*n+pin.phase))=96*i+95 by
      cases pin <;> simp [Pin.phase] <;> omega]
  exact (f.select i).2

end Rule30.Two.Grid.Mux
