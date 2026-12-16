import Rule30.PentaSpliceBellHistory

/-! Exact criterion for a generated command to matter to the
stationary decision. A later high operand erases a distinction.
Every step with a low operand permutes the two possible states. -/
namespace Rule30.Penta.Splice.Bell
open Rotor.Front.Pair.Compass.Queue.Flare
open Tidepool (Film)
set_option Elab.async false
variable {x : Row} {k n : Nat} {d : Bool} {u v : Program}

def single (k : Nat) : Schedule := fun i => decide (i=k)
def retained (v : Program) := ∀z ∈ v,z.2=false
def sounds (A : Film) := ∃t,Pin.Passage.pair (fun v => A v 2) t

theorem affected (v : Program) (a b : Bool) :
    stateAt v a≠stateAt v b ↔ a≠b ∧ retained v := by
  induction v generalizing a b with
  | nil => simp [stateAt,retained]
  | cons z v ih =>
    obtain ⟨p,w⟩ := z
    rw [stateAt,stateAt,ih,retained,retained,List.forall_mem_cons]
    have e : op p w a≠op p w b ↔ a≠b ∧ w=false := by
      cases p <;> cases w <;> cases a <;> cases b <;> decide
    rw [e,and_assoc]

theorem revised (u v : Program) (p b : Bool) :
    tune (single u.length) (u++(p,b)::v)=u++(!p,b)::v := by
  have a : tune (single u.length) u=u := by
    exact Eq.trans (b:=tune off u) (List.mapIdx_eq_mapIdx_iff.mpr
      (fun i l => by simp [single,off,Nat.ne_of_lt l])) (ordinary u)
  unfold tune at *
  rw [List.mapIdx_append,List.mapIdx_cons,a]
  simp only [single,Nat.zero_add,decide_true,Bool.xor_true]
  congr 2
  exact Eq.trans (b:=tune off v) (List.mapIdx_eq_mapIdx_iff.mpr
    (fun i l => by simp [off])) (ordinary v)

theorem impact (u v : Program) (p b d : Bool) :
    stateAt (tune (single u.length) (u++(p,b)::v)) d≠stateAt (u++(p,b)::v) d ↔
    retained v := by
  rw [revised,combine,combine,stateAt,stateAt,affected]
  have h : op (!p) b (stateAt u d)≠op p b (stateAt u d) := by
    unfold op result
    cases p <;> cases b <;> cases stateAt u d <;> decide
  exact and_iff_right h

theorem detects (f : Schedule) (h : Ready x u d) :
    sounds (history x u.length f u.length) ↔ stateAt (tune f u) d=true :=
  (receive f h).2.2.detects

theorem causal (p b : Bool) (h : Ready x (u++(p,b)::v) d) :
    let n := (u++(p,b)::v).length
    ((sounds (history x n (single u.length) n) ↔ ¬Column.detects x) ↔ retained v) := by
  dsimp only
  have a : Column.detects x ↔ stateAt (u++(p,b)::v) d=true := (record h).detects
  rw [detects (single u.length) h,a,←impact u v p b d]
  generalize stateAt (tune (single u.length) (u++(p,b)::v)) d=q
  generalize stateAt (u++(p,b)::v) d=r
  cases q <;> cases r <;> decide

theorem autonomous (u : Program) (d : Bool) :
    let x := row u d
    (Column.detects x ↔ stateAt u d=true) ∧
    Pin.Passage.Verdict (fun t => run x t 2) (stateAt u d) (due u.length) :=
  ⟨(record (ready u d _)).detects,record (ready u d _)⟩

end Rule30.Penta.Splice.Bell
