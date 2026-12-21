import Rule30.BobbinLogicReturnCyclerTwinStair

/-! A single core and a residue in Fin 25 capture the front-controller
test, even if the adjacent population has slipped by arbitrarily many
units. The stopped phase provides this requirement for every table. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Turing
set_option Elab.async false
set_option maxRecDepth 20000

def ending (q : Digit) : Nat → Tape
  | 0 => []
  | n+1 => ending (previous true q) n ++ [previous true q+1]

variable {p q i : Digit} {w f : Tape}

theorem Gap.last (g : Gap true p (w++[i]) q) :
    Gap true p w (previous true q) ∧ i=previous true q+1 := by
  induction w generalizing p with
  | nil =>
    rw [List.nil_append] at g
    cases g with
    | cons h =>
      cases h
      rw [show previous true (onward true p)=p from
        (show ∀ d, previous true (onward true d)=d by decide) p]
      exact ⟨.nil _,rfl⟩
  | cons d w ih =>
    rw [List.cons_append] at g
    cases g with
    | cons h =>
      obtain ⟨a,b⟩ := ih h
      exact ⟨.cons a,b⟩

theorem Gap.spell (h : Gap true p w q) : w=ending q w.length := by
  suffices ∀ n : Nat, ∀ q : Digit, ∀ w : Tape, Gap true p w q →
      w.length=n → w=ending q n from this _ _ _ h rfl
  intro n
  induction n with
  | zero => exact fun _ _ _ e => List.eq_nil_of_length_eq_zero e
  | succ n ih =>
    intro q w h e
    obtain ⟨a,d,t,k⟩ := Action.split e
    rw [t] at h ⊢
    obtain ⟨g,l⟩ := h.last
    rw [ending,ih _ _ g k,l]

theorem shift (k : Nat) : ending 4 (k+25)=ending 4 k++stair := by
  iterate 25 rw [show ∀n : Nat, n+1=n.succ from fun _ => rfl,ending]
  simp only [List.append_assoc]
  rfl

theorem residue (k : Nat) :
    ending 4 k=ending 4 (k%25)++Action.rep stair (k/25) := by
  suffices ∀ j : Nat, ending 4 (k%25+25*j)=ending 4 (k%25)++Action.rep stair j by
    have h := this (k/25)
    rw [show k%25+25*(k/25)=k by omega] at h
    exact h
  intro j
  induction j with
  | zero => rw [Nat.mul_zero,Nat.add_zero,Action.rep,List.append_nil]
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,shift,ih,Action.rep.back,List.append_assoc]

def reduced (f : Tape) := (core true 4 f).ones.reverse

theorem shortForm (f : Tape) (signal : Bool) :
    ∃ k : Fin 25, Six f signal ↔ Six (reduced f++ending 4 k.val) signal := by
  obtain ⟨w,t,h⟩ := origin true 4 f
  change f=reduced f++w at t
  refine ⟨⟨w.length%25,by omega⟩,?_⟩
  conv => lhs;arg 1;rw [t,h.spell,residue,←List.append_assoc]
  exact arbitrary _

theorem universalCondition {σ : Type} {p : Table σ} {u : Phase (Option σ) → Control}
    (g : passes p u) : ∃ k : Fin 25,
      Six (reduced (profile (u (.head none false)))++ending 4 k.val) true := by
  obtain ⟨k,h⟩ := shortForm (profile (u (.head none false))) true
  exact ⟨k,h.mp (stopped g)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
