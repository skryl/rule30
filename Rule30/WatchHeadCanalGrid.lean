import Rule30.WatchHeadCanalEdgeWrites

/-! Independent data cells at a fixed stride in the original
periodic medium. Only their common displacement depends on length.
Every first one creates the same literal detector word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
open Compass.Pulse (Word)
open Latch (translate move)
open Edge (detector)

def unit (m : Nat) := 2^(36*m-7)
def time (m i : Nat) := 533*(unit m+i)+5
def field := translate 7 Edge.source
def point (m i : Nat) : Int := -↑(time m i)
def board (w : Word) : Row := fun x =>
  let y := point w.length 0-x
  if 0≤y ∧ y%533=0 then (w[y.toNat/533]?).getD false else field x

inductive First : Word → Nat → Prop where
  | head (w : Word) : First (true::w) 0
  | tail {w : Word} {i : Nat} : First w i → First (false::w) (i+1)

variable {w : Word} {i : Nat}

theorem First.hit (h : First w i) : w[i]?=some true ∧ i<w.length := by
  induction h with
  | head => simp
  | tail _ ih => exact ⟨ih.1,Nat.succ_lt_succ ih.2⟩

theorem First.earlier (h : First w i) {j : Nat} (l : j<i) : w[j]?=some false := by
  induction h generalizing j with
  | head => omega
  | tail _ ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (by omega)

theorem occurs (w : Word) : true∈w ↔ ∃ i, First w i := by
  constructor
  · induction w with
    | nil => simp
    | cons a w ih =>
      intro h
      cases a
      · obtain ⟨i,r⟩ := ih (by simpa using h)
        exact ⟨_,.tail r⟩
      exact ⟨_,.head w⟩
  rintro ⟨i,h⟩
  exact List.mem_of_getElem? h.hit.1

theorem intact (m i : Nat) : field (point m i)=false := by
  rw [field,translate,point,show -↑(time m i)-7=(0:Int)-↑(time m i+7:Nat) by omega,
    Edge.safe.1,←period,show (time m i+7)%533=12 by unfold time;omega]
  decide +kernel

theorem letter (w : Word) (i : Nat) :
    board w (point w.length i)=(w[i]?).getD false := by
  have e : point w.length 0-point w.length i=533*↑i := by unfold point time;omega
  rw [board]
  rw [e,if_pos (by omega),show (533*↑i:Int).toNat/533=i by omega]

theorem plain (w : Word) (x : Int) (h : ∀ i, x≠point w.length i) : board w x=field x := by
  rw [board]
  rw [if_neg]
  intro g
  apply h ((point w.length 0-x).toNat/533)
  unfold point time at *
  omega

theorem same (h : true∉w) : board w=field := by
  funext x
  by_cases e : ∃ i, x=point w.length i
  · obtain ⟨i,rfl⟩ := e
    rw [letter,intact]
    cases g : w[i]? with
    | none => rfl
    | some b =>
      cases b
      · rfl
      exact False.elim (h (List.mem_of_getElem? g))
  exact plain _ _ (fun i l => e ⟨i,l⟩)

theorem edge (h : First w i) : Rightmost (board w) field (point w.length i) := by
  constructor
  · rw [letter,h.hit.1,intact];decide
  intro x hx
  by_cases e : ∃ j, x=point w.length j
  · obtain ⟨j,rfl⟩ := e
    rw [letter,intact,h.earlier (by unfold point time at hx;omega)];rfl
  exact plain _ _ (fun j l => e ⟨j,l⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
