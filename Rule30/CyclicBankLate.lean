import Rule30.CyclicBankPortEdit

/-! A later five-zero detector and a single-column detector. A one-cell
intervention on the second physical payload abolishes the corresponding
five-zero event, after the station read. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

def late : Detector := ⟨291,[false,false,false,false,false],by decide⟩
def later (f : Samples) : Samples := fun u j => f u (j+51)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check (q : Fin 272) (a : Record) :
    clear (later (picture q.val a))=(decide (q.val=55) && active a) ∧
    notice (later (picture q.val a))=(decide (q.val=53) && active a) := by
  cases a;decide +revert +kernel

theorem late.hits (x : Row) :
    late.fires x ↔ clear (later (seen x 0))=true := by
  let y : Row := fun j => x (j+51)
  have q : late.fires x ↔ detector.fires y := by
    constructor
    · intro h i
      change x (240+↑i.val+51)=_
      rw [show 240+(i.val:Int)+51=291+(i.val:Int) by omega]
      exact h i
    · intro h i
      change x (291+↑i.val)=_
      rw [show 291+(i.val:Int)=240+(i.val:Int)+51 by omega]
      exact h i
  rw [q,Rule30.CyclicBank.hits];rfl

theorem late.timing (s : Bank) (t : Nat) :
    (late.fires (run (row s) t) ↔ t%272=55 ∧ active (s ↑(t/272))=true) ∧
    (notice (later (seen (row s) t))=true ↔ t%272=53 ∧ active (s ↑(t/272))=true) := by
  let n := t/272
  let q := t%272
  have l : q<272 := by unfold q;omega
  obtain ⟨a,b⟩ := check ⟨q,l⟩ (s (index n q))
  have h (u j : Nat) (lu : u≤5) (lj : 291≤j) (uj : j≤295) :
      seen (row s) t u j=picture q (s (index n q)) u j := by
    have r := picture.valid s n q u j l lu (by omega) (by omega) (by omega)
    rw [show 272*n+q=t from Nat.div_add_mod t 272] at r
    exact r
  dsimp only [clear,later] at a
  dsimp only [notice,later] at b
  rw [←h 0 291 (by decide) (by decide) (by decide),
    ←h 0 292 (by decide) (by decide) (by decide),
    ←h 0 293 (by decide) (by decide) (by decide),
    ←h 0 294 (by decide) (by decide) (by decide),
    ←h 0 295 (by decide) (by decide) (by decide)] at a
  have f (u : Nat) (lu : u≤5) := h u 292 lu (by decide) (by decide)
  rw [←f 0 (by decide),←f 1 (by decide),←f 2 (by decide),
    ←f 3 (by decide),←f 4 (by decide),←f 5 (by decide)] at b
  constructor
  · rw [late.hits]
    change clear (later (seen (row s) t))=true ↔ _
    dsimp only [clear,later]
    rw [a,Bool.and_eq_true,decide_eq_true_eq]
    exact and_congr_right (fun e => by rw [index,if_pos (by omega)])
  dsimp only [notice,later]
  rw [b,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right (fun e => by rw [index,if_pos (by omega)])

theorem late.erase (s : Bank) (i : Nat) (a : active (s i)=true) :
    let y := edit (run (row s) 9) (245-272*(i:Int))
    late.fires (run (row s) (272*i+55)) ∧ ¬late.fires (run y (272*i+46)) := by
  have r : Rightmost (run (edit (run (row s) 9) (245-272*(i:Int))) (272*i))
      (run (row s) (272*i+9)) 245 := edge s i 1
  have d := r.after 46
  rw [←run_add,←run_add] at d
  have v := (late.timing s (272*i+55)).1.mpr
    ⟨by omega,by rw [show (272*i+55)/272=i by omega];exact a⟩
  refine ⟨v,fun e => d.1 ?_⟩
  exact (e ⟨0,by decide⟩).trans (v ⟨0,by decide⟩).symm

end Rule30.CyclicBank
