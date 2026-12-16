import Rule30.TrackFlagGlideRawMotion

/-! A fixed local detector with no phase clock. The two input rows
are read only on offsets −3 through 11 in the previous view and
0 through 8 in the current one. Uniqueness keeps ambiguous views
from being interpreted as an appointment. -/
namespace Rule30.TrackFlag.Glide.Raw
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

def moves : List Int := [-2,-1,0,1,2]
def symbols : List Int := [-2,-1,1]
def possible (old now : Row) (v : Int) :=
  (List.range 9).all fun i => now i == step old (v+↑i)
def only (old now : Row) (v : Int) :=
  moves.all fun j => (j==v) || !possible old now j
def lens (old now : Row) :=
  if now 0 then symbols.find? (only old now) else none

def view (p : CTS.Program) (x : Row) (t : Nat) : Row := fun i => run x t (path p t+i)
def message (p : CTS.Program) (x : Row) (t : Nat) :=
  lens (view p x (t-1)) (view p x t)

variable {p : CTS.Program} {t u e d : Nat} {x : Row} {w : Word} {v : Int}

theorem actual (g : 0<t) (x : Row) (j : Int) :
    step (view p x (t-1)) j=run x t (path p (t-1)+j) := by
  cases t with
  | zero => omega
  | succ t =>
    simp only [Nat.add_sub_cancel,step,view,run]
    rw [show path p t+(j-1)=path p t+j-1 by omega,Int.add_assoc]

theorem consistent (p : CTS.Program) (x : Row) (g : 0<t) :
    possible (view p x (t-1)) (view p x t) (velocity p t)=true := by
  rw [possible,List.all_eq_true]
  intro i _
  rw [beq_iff_eq,actual g,velocity,show path p (t-1)+(path p t-path p (t-1)+↑i)=path p t+↑i by omega]
  rfl

theorem sound (g : 0<t) (h : message p x t=some v) :
    run x t (path p t)=true ∧ v∈symbols ∧ velocity p t=v := by
  rw [message,lens] at h
  split at h
  · rename_i y
    have c := List.find?_some h
    rw [only,List.all_eq_true] at c
    have r := c _ (bounded p t g)
    rw [consistent _ _ g,Bool.not_true,Bool.or_false,beq_iff_eq] at r
    exact ⟨by simpa only [view,Int.add_zero] using y,List.mem_of_find?_eq_some h,r⟩
  contradiction

theorem event (h : message p ((Queue.code p).row w) t=some v) :
    ∃e d,Event p e t d := by
  cases t with
  | zero =>
    simp only [message,lens,show view p ((Queue.code p).row w) 0 0=false by
      rw [view,Int.add_zero,startBlank],Bool.false_eq_true,if_false] at h
    contradiction
  | succ t =>
    obtain ⟨b,r,y⟩ := sound (by omega) h
    simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at r
    apply Classical.byContradiction
    intro n
    have q := ordinary n
    have z : lag p (t+1)=0 := by omega
    rw [blank w z] at b
    contradiction

theorem emits (g : 0<t) (b : run x t (path p t)=true) (r : velocity p t∈symbols)
    (m : ∀j∈moves,j≠velocity p t → ∃i : Nat,i<9 ∧
      run x t (path p t+↑i)≠run x t (path p (t-1)+(j+↑i))) :
    (message p x t).isSome=true := by
  have f : only (view p x (t-1)) (view p x t) (velocity p t)=true := by
    rw [only,List.all_eq_true]
    intro j l
    by_cases e : j=velocity p t
    · rw [e,beq_self_eq_true,Bool.true_or]
    obtain ⟨i,a,d⟩ := m j l e
    rw [Bool.or_eq_true]
    right
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro c
    rw [possible,List.all_eq_true] at c
    have y := c i (List.mem_range.mpr a)
    rw [beq_iff_eq,actual g] at y
    exact d y
  rw [message,lens,if_pos (show view p x t 0=true by rw [view,Int.add_zero,b])]
  cases w : symbols.find? _ with
  | none => exact False.elim (List.find?_eq_none.mp w _ r f)
  | some => rfl

theorem pulseTag (h : Event p e t d) : velocity p t∈symbols := by
  rw [stepAt h]
  cases h with
  | reset z => rw [reset];decide
  | photo z i b l => rw [photo];cases b <;> decide

end Rule30.TrackFlag.Glide.Raw
