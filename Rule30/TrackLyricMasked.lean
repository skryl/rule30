import Rule30.PentaTollEastStrikeGridFifoPositive
import Rule30.TrackLyricLeap

/-! The active mask of the preliminary commands is now an arbitrary
function of position. Each command uses exactly one original bit in
the head register. Only the finite mask prefix is loaded into the row.
The terminal circuit and its unbounded positive reports are unchanged. -/
namespace Rule30.TrackLyric.Masked
open Penta.Toll.East.StrikeGrid
open Penta.Toll.East.StrikeGrid.Fifo
open Penta.Toll.East.StrikeGrid.Fifo.Cyclic (Command)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 700

abbrev Mask := Nat → Bool
def plan (f : Mask) (p : List Bool) (k : Nat) : Command :=
  if k<p.length then some (f k,p[k+1]?) else none
def supply (f : Mask) (p : List Bool) := Positive.controller.supply (plan f p)
def flag (f : Mask) (p : List Bool) : Nat → Bool
  | 0 => false
  | k+1 => flag f p k || (p[k]?.getD false && f k)
def state (f : Mask) (p : List Bool) (k : Nat) : Quint.Label :=
  if l : k<p.length then Stem.packet p[k] (!flag f p k)
  else Closed.packet (Append.post (!flag f p k) (k-p.length))
def install (f : Mask) (p : List Bool) :=
  Positive.controller.install (plan f p) p.length 1 (state f p 0)
def report (f : Mask) (p : List Bool) (k : Nat) :=
  decide (p.length≤k) && flag f p p.length

variable {x y : Row} {f : Mask} {p : List Bool} {k : Nat}

theorem initial (f : Mask) (a : Bool) (p : List Bool) :
    install f (a::p)=Positive.controller.install (plan f (a::p)) (a::p).length 1 (Stem.packet a true) := by
  have h : state f (a::p) 0=Stem.packet a true := by rw [state,dif_pos (by simp)];rfl
  rw [install,h]

theorem fires (f : Mask) (p : List Bool) (k : Nat) :
    flag f p k=true ↔ ∃i,i<k ∧ p[i]?=some true ∧ f i=true := by
  induction k with
  | zero => simp [flag]
  | succ k ih =>
    have b : p[k]?.getD false=true ↔ p[k]?=some true := by
      cases p[k]? <;> simp
    rw [flag,Bool.or_eq_true,Bool.and_eq_true,b,ih]
    constructor
    · rintro (⟨i,l,d,h⟩|⟨d,h⟩)
      · exact ⟨i,by omega,d,h⟩
      exact ⟨k,by omega,d,h⟩
    rintro ⟨i,l,d,h⟩
    by_cases e : i=k
    · subst i;exact .inr ⟨d,h⟩
    exact .inl ⟨i,by omega,d,h⟩

theorem fixed (l : p.length≤k) : flag f p k=flag f p p.length := by
  induction k with
  | zero => rw [show p.length=0 by omega]
  | succ k ih =>
    by_cases h : p.length=k+1
    · rw [h]
    have d : p.length≤k := by omega
    simp [flag,List.getElem?_eq_none d,ih d]

theorem update (f : Mask) (l : k<p.length) :
    flag f p (k+1)=(flag f p k || (p[k] && f k)) := by
  rw [flag,List.getElem?_eq_getElem l];rfl

theorem repeats (f : Mask) (p : List Bool) : Controller.Repeats (plan f p) p.length 1 :=
  ⟨by decide,fun i l => by rw [plan,plan,if_neg (by omega),if_neg (by omega)]⟩

theorem next (f : Mask) (l : k<p.length) :
    state f p (k+1)=Append.following p[k+1]? (!(flag f p k || (p[k] && f k))) := by
  by_cases d : k+1<p.length
  · rw [state,dif_pos d,List.getElem?_eq_getElem d,update f l]
    rfl
  rw [state,dif_neg d,List.getElem?_eq_none (by omega),
    show k+1-p.length=0 by omega,update f l]
  rfl

theorem cycle (f : Mask) (p : List Bool) (k : Nat)
    (h : Held x (Positive.load (plan f p k) y) (state f p k)) :
    Stem.Cycle x y (state f p (k+1)) (report f p k) := by
  by_cases l : k<p.length
  · rw [state,dif_pos l,plan,if_pos l] at h
    rw [next f l,show report f p k=false by simp [report,show ¬p.length≤k by omega]]
    cases a : f k
    · rw [a,Positive.load] at h
      rw [Bool.and_false,Bool.or_false]
      exact (Cyclic.ignored _ _ _ h).1
    rw [a,Positive.load] at h
    rw [Bool.and_true]
    exact Positive.emit _ _ _ h
  have d : p.length≤k := by omega
  rw [state,dif_neg l,plan,if_neg l,Positive.load] at h
  have z : report f p k=Drain.empty (Append.post (!flag f p k) (k-p.length)) := by
    apply Bool.eq_iff_iff.mpr
    rw [report,decide_eq_true d,Bool.true_and,Append.post,Reference.state,fixed d]
    cases flag f p p.length <;> simp
  rw [state,dif_neg (by omega),fixed (show p.length≤k+1 by omega),
      ←fixed d,show k+1-p.length=k-p.length+1 by omega,z]
  exact Stem.terminal _ h

theorem slot (h : Held x (supply f p k) (state f p k)) :
    Stem.Cycle x (supply f p (k+1)) (state f p (k+1)) (report f p k) :=
  cycle f p k ⟨h.base.trans (Positive.controller.assembled (plan f p) k),h.data⟩

theorem runs (h : Held x (supply f p 0) (state f p 0)) (k : Nat) :
    Held (run x (524288*k)) (supply f p k) (state f p k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact (slot ih).next

theorem built (f : Mask) (p u : List Bool) :
    (install f p).row u=Positive.controller.row (plan f p) (state f p 0) u :=
  Positive.controller.built (repeats f p)
    (fun k => (runs (f:=f) (p:=p) (Positive.controller.seed (plan f p) (state f p 0) []) k).base) u

theorem seed (f : Mask) (p u : List Bool) : Held ((install f p).row u) (supply f p 0) (state f p 0) := by
  rw [built]
  exact Positive.controller.seed _ _ _

theorem east (f : Mask) (p u : List Bool) (j : Int) (l : 8≤j) :
    (install f p).row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem front (f : Mask) (u : List Bool) (l : k<p.length) :
    let x := run ((install f p).row u) (524288*k)
    x 7=p[k] ∧ x 2=(!flag f p k) := by
  have a := runs (seed f p u) k
  rw [state,dif_pos l] at a
  exact ⟨(Stem.sample a 7 (by decide)).trans (Stem.observe _ _).1,
    (Stem.sample a 2 (by decide)).trans (Stem.observe _ _).2⟩

end Rule30.TrackLyric.Masked
