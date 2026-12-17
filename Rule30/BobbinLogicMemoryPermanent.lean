import Rule30.BobbinLogicMemoryAutomatic

/-! If the count ever stops admitting fresh powers of five, one
fixed finite driver regenerates every binary data word forever.
At least five actual 3s are consumed on each sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open HiddenTile.Ivy.Fifo (Word)
open Energy (threes)
open Pendulum (iterate delta Locked)
set_option Elab.async false

def Keeps (n : Nat) := Locked 0 (driver (n+1))

variable {n t k : Nat}

theorem stableCopies (h : Stable k) (d : 5^k∣n+1) : Keeps n := by
  intro u
  obtain ⟨j,l⟩ := d
  rw [l,driver,Action.rep.mul]
  exact (h u).multiple _

theorem data.repeat (t : Nat) (u : Word) : data (t+2) u=data t u := by
  have e : digit (t+2)=digit t := by
    funext b
    rw [digit,digit,show (t+2)%2=t%2 by omega]
  rw [data,data,e]

theorem data.inject (t : Nat) (u v : Word) : data t u=data t v ↔ u=v := by
  have a (w : Word) : (data t w).map (fun i => i==0)=w := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [data,List.map_cons,List.map_cons,←data,ih]
      cases b
      · simp only [digit,Bool.false_eq_true,if_false];split <;> rfl
      rfl
  exact ⟨fun h => (a u).symm.trans ((congrArg (List.map (fun i : Digit => i==0)) h).trans (a v)),
    congrArg _⟩

def residual (n t : Nat) := iterate 1 (driver n) t

theorem Keeps.fixed (h : Keeps n) (t : Nat) : (send 1 (residual n t)).write=0 := by
  have a : delta 0 (marker++driver n) t=0 := h _ _ (Nat.lt_succ_self t)
  rw [discharge] at a
  exact a

theorem Keeps.run (h : Keeps n) (u : Word) (t : Nat) :
    turns (state (driver n) 0 u) t=state (residual n t) t u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [turns,ih]
    have e : state (residual n t) t u=state (residual n t) (t+2) u := by
      rw [state,state,data.repeat]
    rw [e,turn,state,List.append_assoc,send.append,h.fixed,send.append,hold,
      show (⟨0,data (t+1) u⟩ : State).write=0 by rfl,
      show send 0 marker=⟨1,marker⟩ by decide]
    simp only [state,pre,List.append_assoc]
    rfl

theorem Keeps.active (h : Keeps n) (u : Word) (t : Nat) :
    5≤threes (turns (state (driver n) 0 u) t).ones := by
  have a := h.fixed t
  rw [Affine.endAt] at a
  have p : (Branch.jump (residual n t)).val=4 :=
    (show ∀i : Digit,1+i=0 → i.val=4 by decide) _ a
  rw [←Energy.threes.cursor] at p
  change threes (residual n t)%5=4 at p
  rw [h.run,state]
  change 5≤threes (residual n t++data t u++marker)
  rw [Energy.threes.join,Energy.threes.join,show threes marker=1 by decide]
  omega

theorem Keeps.distinct (h : Keeps n) (u v : Word) (t : Nat) :
    turns (state (driver n) 0 u) t=turns (state (driver n) 0 v) t ↔ u=v := by
  rw [h.run,h.run,state,state,State.mk.injEq,List.append_cancel_right_eq,
    List.append_cancel_left_eq,data.inject,eq_self,true_and]

theorem Keeps.live (h : Keeps n) (u : Word) : ¬drains (state (driver n) 0 u) := by
  rintro ⟨t,e⟩
  have a := h.active u t
  rw [e] at a;contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
