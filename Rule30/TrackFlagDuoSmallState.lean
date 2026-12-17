import Rule30.TrackFlagDuoReader

/-! A smaller reader accepts a stop tag only while idle. It skips
the next two pairs, requires five consecutive blanks and then waits
for the two-pair terminator. All overlapping tags are ignored.
This file proves soundness for every stream of pairs. -/
namespace Rule30.TrackFlag.Walk.Duo.Small
set_option Elab.async false
set_option maxHeartbeats 1800000

inductive State where
  | idle (old : Option Sight)
  | flight (i : Fin 8)
  | pending
  deriving DecidableEq

def bump (i : Fin 8) : Fin 8 := ⟨min 7 (i.val+1),by omega⟩

def next (s : State) (u : Sight) : State :=
  match s with
  | .idle none => .idle (some u)
  | .idle (some old) => if stopped old u then .flight 0 else .idle (some u)
  | .flight i =>
    if i.val<2 ∨ u=blank then .flight (bump i)
    else if i.val=7 ∧ u=tip then .pending
    else .idle (some u)
  | .pending => .idle (some u)

def emit (s : State) (u : Sight) := decide (s=.pending ∧ u=peak)

def state (f : Nat → Sight) : Nat → State
  | 0 => .idle none
  | t+1 => next (state f t) (f t)

def hit (f : Nat → Sight) (t : Nat) := emit (state f t) (f t)

def saved (f : Nat → Sight) (t : Nat) : State → Prop
  | .idle none => t=0
  | .idle (some b) => 0<t ∧ b=f (t-1)
  | .flight i => ∃j,tag f j=true ∧ j<t ∧ i.val=min 7 (t-j-1) ∧
      ∀u,j+3≤u → u<t → f u=blank
  | .pending => ∃j,tag f j=true ∧ j+9≤t ∧
      (∀u,j+3≤u → u<t-1 → f u=blank) ∧ f (t-1)=tip

theorem fresh (f : Nat → Sight) (t : Nat) :
    saved f (t+1) (.idle (some (f t))) := ⟨Nat.succ_pos _,rfl⟩

theorem tagNext {f : Nat → Sight} {t : Nat} (h : 0<t) :
    tag f t=stopped (f (t-1)) (f t) := by
  cases t with
  | zero => omega
  | succ t => rfl

theorem advance {f : Nat → Sight} {t : Nat} {s : State} (h : saved f t s) :
    saved f (t+1) (next s (f t)) := by
  cases s with
  | idle b =>
    cases b with
    | none => exact fresh f t
    | some b =>
      obtain ⟨a,rfl⟩ := h
      rw [next]
      split
      · rename_i z
        exact ⟨t,by rwa [tagNext a],by omega,by simp;omega,fun u l k => by omega⟩
      exact fresh f t
  | pending => exact fresh f t
  | flight i =>
    obtain ⟨j,z,v,r,b⟩ := h
    rw [next]
    split
    · rename_i c
      refine ⟨j,z,by omega,by unfold bump;simp only;omega,?_⟩
      intro u a d
      by_cases m : u=t
      · rw [m]
        exact c.resolve_left (by omega)
      exact b _ a (by omega)
    split
    · rename_i c
      exact ⟨j,z,by omega,by simpa using b,by simpa using c.2⟩
    exact fresh f t

theorem stored (f : Nat → Sight) (t : Nat) : saved f t (state f t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact advance ih

theorem safe {f : Nat → Sight} {t : Nat} (h : hit f (t+1)=true) : report f t := by
  rw [hit,emit,decide_eq_true_eq] at h
  have c := stored f (t+1)
  rw [h.1,saved,Nat.add_sub_cancel] at c
  obtain ⟨j,z,v,b,d⟩ := c
  exact ⟨⟨j+3,by omega,by rwa [key,Nat.add_sub_cancel],b⟩,d,h.2⟩

end Rule30.TrackFlag.Walk.Duo.Small
