import Rule30.QuickIslandsRingInspect

/-! The occupancy pass inspects each raw tape bit independently.
A one loads true, a zero leaves the current bit unchanged. -/
namespace Rule30.Quick.Islands.Ring.Tag
open Decade (Rail)

def choice (b : Bool) : Option Bool := if b then some true else none

def occupancy : Tape → Rail → Rail
  | [],r => r
  | b::w,r => select (choice b) (occupancy w r)

def keep (w : Tape) : Option Bool := if w.length%6=3 then none else some false

def calibrate (w : Tape) := occupancy w (select (keep w) (west (body w)))

theorem scan_load {w : Tape} {r : Rail} {x : Row} {v : Bool}
    (h : State (occupancy w r) v x) :
    Silent x (240*w.length) ∧
    State r (v || decide (0<mass w)) (run x (240*w.length)) := by
  induction w generalizing x v with
  | nil => simpa [mass] using And.intro (show Silent x 0 from fun _ l => False.elim (by omega)) h
  | cons b w ih =>
    rw [occupancy] at h
    obtain ⟨a,g,_⟩ := setting h
    obtain ⟨c,d⟩ := ih g
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add]
    refine ⟨a.add c,?_⟩
    have e : ((choice b).getD v || decide (0<mass w))=(v || decide (0<mass (b::w))) := by
      cases b <;> simp [choice,mass]
    rwa [e] at d

theorem calibrated {w : Tape} {x : Row} (h : State (calibrate w) false x) :
    Silent x (240*w.length+240) ∧
      armed (body w) (parity w 0) (run x (240*w.length+240)) := by
  obtain ⟨s,g⟩ := scan_load h
  obtain ⟨a,b,_⟩ := setting g
  have e : (keep w).getD (false || decide (0<mass w))=parity w 0 := by
    have z : prefixSize w 0=0 := rfl
    by_cases t : w.length%6=3 <;> simp [parity,z,keep,t]
  rw [e,←run_add] at b
  exact ⟨s.add a,b⟩

theorem incoming {w : Tape} {r : Rail} {x : Row} {v : Bool}
    (h : State (occupancy w r) v x) {i : Nat} (l : i<w.length) :
    run x (240*i) 0=(!bit w i) := by
  induction w generalizing x i v with
  | nil => simp at l
  | cons b w ih =>
    rw [occupancy] at h
    obtain ⟨_,a,e⟩ := setting h
    cases i with
    | zero => cases b <;> exact e
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm,run_add]
      exact ih a (by simpa using l)

theorem distinct_data {w v : Tape} {x : Row} (l : w.length=v.length)
    (a : State (calibrate w) false x) (b : State (calibrate v) false x) : w=v := by
  apply List.ext_getElem l
  intro i h g
  have q := Bool.not_inj ((incoming a h).symm.trans (incoming b g))
  simpa only [bit,List.getElem?_eq_getElem h,List.getElem?_eq_getElem g,Option.getD_some] using q

theorem occupy_aligned (w : Tape) {r : Rail} {a : Nat} (h : Aligned r a) :
    Aligned (occupancy w r) (a+34560*w.length) := by
  induction w with
  | nil => exact h
  | cons b w ih =>
    rw [occupancy,List.length_cons,Nat.mul_succ,←Nat.add_assoc]
    exact ih.select _

end Rule30.Quick.Islands.Ring.Tag
