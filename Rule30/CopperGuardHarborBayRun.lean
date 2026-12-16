import Rule30.CopperGuardHarborBayGate

/-! A command is the contents of sites 11 through 19 on the
actual row. It is never supplied by an external sequence. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


open Quick.Decade (row round)
namespace Bay
variable {y : Row} {z k n v : Nat} {b c : Bool} {u : Option Bool}

def sample (x : Row) (k : Nat) := run x (10*k)
def result (x : Row) (k : Nat) :=
  command (operand (sample x k)) (sample x k 10)
def Runs (x : Row) (k : Nat) : Prop := ∀j<k,result x j≠none
def Stops (x : Row) (k : Nat) : Prop := Runs x k ∧ result x k=none

theorem later : sample x (k+1)=run (sample x k) 10 := by
  rw [sample,sample,Nat.mul_succ,run_add]

theorem Runs.ready (q : Runs x k) (h : Ready x) : Ready (sample x k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have w := ih (fun j l => q _ (by omega))
    rw [later]
    cases e : result x k with
    | none => exact False.elim (q k (by omega) e)
    | some b => exact (w.go e).1

theorem Runs.misses (q : Runs x k) (h : Ready x) : Misses x (k+1) := by
  intro i l
  have m : Runs x i := fun j e => q j (by omega)
  exact front (u:=some _) (m.ready h).literal

theorem Runs.writes (q : Runs x k) (h : Ready x) :
    Ready (sample x k) ∧ word (sample x (k+1)) 1 10=encode (result x k) := by
  rw [later]
  exact ⟨q.ready h,(q.ready h).write⟩

theorem Runs.survives (q : Runs x k) (h : Ready x) :
    result x k=some b ↔ Ready (sample x (k+1)) ∧ sample x (k+1) 10=b := by
  rw [later]
  constructor
  · exact (q.ready h).go
  rintro ⟨u,r⟩
  have e := (q.ready h).write
  change word (run (sample x k) 10) 1 10=encode (result x k) at e
  rw [u.literal,r] at e
  cases v : result x k with
  | none => rw [v] at e;cases b <;> contradiction
  | some c => rw [v] at e;cases b <;> cases c <;> first | rfl | contradiction

theorem Stops.stopped (q : Stops x k) (h : Ready x) : Stopped (sample x (k+1)) := by
  rw [later]
  exact (q.1.ready h).stop q.2

theorem Stops.failure (q : Stops x k) (h : Ready x) :
    First x (k+2) ∧ gate x (k+2)=3 := by
  have f := q.stopped h
  have u : gate x (k+2)=3 := by
    change plate (sample x (k+1+1)) 0=3
    rw [later]
    exact f.next
  refine ⟨⟨?_,by omega⟩,u⟩
  intro i l
  by_cases e : i=k+1
  · subst i
    exact front (u:=none) f.2
  exact q.1.misses h _ (by omega)

theorem Stops.first (q : Stops x k) (h : Ready x) :
    FirstPair x 1 (10*k+26) := by
  have u := h.boot.shift (q.failure h).1
  rw [(q.failure h).2,show band 3=6 by decide,show 10*(k+2)+6=10*k+26 by omega] at u
  exact u

end Bay

end Rule30.Copper.GuardHarbor
