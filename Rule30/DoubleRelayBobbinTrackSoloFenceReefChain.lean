import Rule30.DoubleRelayBobbinTrackSoloFenceReefProgram

/-! Re-entrance on unmodified periodic stock, and interventions on any generated intermediate token of a programmed run. Two binary token substitutions differ at just the selector site. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

variable {x y : Row} {d : Int}

theorem Base.copies (h : Base x d) (k : Nat) (w : 0<k) :
    Copy (run x (6*k)) (d-3*↑k) (result x d) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [show d-3*↑(0+1:Nat)=d-3 by omega]
      exact h.returning
    | succ k =>
      have g := ih (by omega)
      have e := g.ready.returning
      rw [g.value,←run_add,show 6*(k+1)+6=6*(k+1+1) by omega,
        show d-3*↑(k+1)-3=d-3*↑(k+1+1) by omega] at e
      exact e

theorem Base.reuse (h : Base x d) (k : Nat) :
    run x (6*k+4) (d-3*↑k)=result x d := by
  cases k with
  | zero => simpa using h.output
  | succ k =>
    have a := h.copies (k+1) (by omega)
    rw [run_add,a.ready.output,a.value]

namespace Script
open Cmd

/-- Overwrite a ternary state at a command boundary, without
altering either side of the three-site packet. -/
def replace (x : Row) (d : Int) (q : Token) : Row :=
  fun i => if d≤i ∧ i<d+3 then (code q).testBit (i-d).toNat else x i

theorem replaced (x : Row) (d : Int) (q : Token) : Holds (replace x d q) d q := by
  intro i l
  rw [atSite,replace,if_pos (by omega),show (d+(0+↑i)-d).toNat=i by omega]

theorem oneSite (x : Row) (d : Int) (a b : Bool) {i : Int} (l : i≠d+1) :
    replace x d (token a) i=replace x d (token b) i := by
  rw [replace,replace]
  split
  · rcases (show i=d ∨ i=d+2 by omega) with rfl|rfl
    · rw [Int.sub_self];cases a <;> cases b <;> decide
    rw [show (d+2-d).toNat=2 by omega]
    cases a <;> cases b <;> decide
  rfl

variable {n : Nat} {u v : List Cmd} {q : Token}

theorem Ready.resume (h : Ready x (start n (u++v)) (u++v)) :
    Ready (run x (ticks u)) (start n v) v := by
  have a := h.prefix
  rw [show start n (u++v)-drift u=start n v by simp [start,drift];omega] at a
  exact a

theorem Ready.restart (h : Ready x (start n (u++v)) (u++v)) (z : enough n (u++v))
    (s : Token) :
    Decision (replace (run x (ticks u)) (start n v) s) (date n v) (bit (eval v s)) := by
  have l := z.2
  rw [List.length_append] at l
  have k : enough n v := ⟨z.1,by omega⟩
  apply Ready.hear _ k (replaced _ _ _)
  exact h.resume.alter (fun i a => if_neg (by omega))

theorem Ready.stored (h : Ready x (start n (u++v)) (u++v)) (s : Holds x (start n (u++v)) q) :
    Holds (run x (ticks u)) (start n v) (eval u q) := by
  have e := h.exec s
  rw [show start n (u++v)-drift u=start n v by simp [start,drift];omega] at e
  exact e

theorem Ready.pulled (h : Ready x (start n (select::(u++v))) (select::(u++v))) :
    Holds (run x (6+ticks u)) (start n v)
        (eval u (token (result x (start n (select::(u++v)))))) := by
  have a := h.next
  rw [show start n (select::(u++v))-3=start n (u++v) by
    unfold start drift;rw [List.length_cons];omega] at a
  have r := capture a.1
  rw [show start n (select::(u++v))-3=start n (u++v) by
    unfold start drift;rw [List.length_cons];omega] at r
  rw [run_add]
  exact a.2.stored r

end Script

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
