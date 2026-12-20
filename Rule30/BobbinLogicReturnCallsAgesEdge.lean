import Rule30.BobbinLogicReturnCountdown
import Rule30.BobbinLogicTailResult

/-! Work backwards from the phases on the right edge of a block. A
suffix of the input determines a suffix of the output independently
of the unknown prefix. This is useful when the known right phases
would expand a suffix too quickly for a returning control word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Edge
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
open Reel (ticks)
open Tail
set_option Elab.async false
set_option maxRecDepth 12000

def Ends (w v : Tape) := ∃u,w=u++v

def Propagates (t v r : Tape) := ∀⦃s z w⦄,Sends s z t w → Ends z v → Ends w r

variable {s t z w u v r q : Tape}

theorem edge (h : Sends s v t r) : Propagates t v r := by
  rintro y a b g ⟨c,rfl⟩
  have f := g.1
  rw [Action.append,←h.1] at f
  have k := Stack.Countdown.cancel f
  refine ⟨Action.below c y,?_⟩
  rw [←g.2,Action.below.product,k,h.2]

theorem Ends.size (e : Ends w v) : v.length≤w.length := by
  obtain ⟨a,rfl⟩ := e
  simp

theorem Ends.trans (e : Ends w v) (d : Ends v r) : Ends w r := by
  obtain ⟨a,rfl⟩ := e
  obtain ⟨b,rfl⟩ := d
  exact ⟨a++b,(List.append_assoc _ _ _).symm⟩

theorem Ends.cancel (e : Ends (w++v) (r++v)) : Ends w r := by
  obtain ⟨a,h⟩ := e
  rw [←List.append_assoc] at h
  exact ⟨a,List.append_cancel_right h⟩

theorem Propagates.thenRun (p : Propagates s u v) (g : Propagates t v w) :
    Propagates (s++t) u w := by
  intro i a b h e
  have m := congrArg List.length h.1
  rw [Action.length,List.length_append] at m
  let x := i.take s.length
  let y := i.drop s.length
  have k : x++y=i := List.take_append_drop _ _
  rw [←k] at h
  have f := h.1
  rw [Action.extend] at f
  have l : (Action.act a x).length=s.length := by simp [Action.length,x,m]
  have left : Action.act a x=s := by
    have z := congrArg (List.take s.length) f
    rw [List.take_left,←l,List.take_left] at z
    exact z
  rw [left] at f
  exact g ⟨List.append_cancel_left f,by rw [←h.2,Action.below.append]⟩ (p ⟨left,rfl⟩ e)

theorem bound (w : Word) : value w+1 < 5^w.length+1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,Nat.pow_succ,value]
    cases b <;> simp only [digit] <;> simp <;> omega

theorem profit (w : Word) (ne : w≠[]) : value w + 1 < 5^w.length := by
  cases w with
  | nil => contradiction
  | cons b w =>
    have h := bound w
    rw [List.length_cons,Nat.pow_succ,value]
    cases b <;> simp [digit] <;> omega

theorem after (n : Nat) (l : 0<n) (w : Word) :
    ∃m,n≤m ∧ (w≠[] → n<m) ∧ 5^w.length*n=m+value w := by
  cases w with
  | nil => exact ⟨n,Nat.le_refl _,by simp,by simp [value]⟩
  | cons b w =>
    have h := profit (b::w) (List.cons_ne_nil _ _)
    have k := Nat.mul_le_mul_right (n-1) (show 1≤5^(b::w).length by omega)
    rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at k
    have e := Nat.mul_le_mul_left (5^(b::w).length) l
    rw [Nat.mul_one] at e
    exact ⟨5^(b::w).length*n-value (b::w),by omega,by omega,by omega⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Edge
