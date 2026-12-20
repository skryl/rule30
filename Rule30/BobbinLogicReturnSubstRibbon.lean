import Rule30.BobbinLogicReturnSubstDescent
import Rule30.BobbinLogicTailMirrorCarryRibbonScale

/-! A non-permutation composition of the three Ribbon substitutions
cannot be decoded by a transparent fixed history. The basis may be
any pair of noncommuting words, including the literal symbols 0 and 2. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ribbon
open Calls.Tail.Mirror.Carry.Ribbon.Scale
open Calls.Tail.Mirror.Carry.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false

theorem joined (ops : List Op) (u v : Word) :
    Scale.run ops (u ++ v)=Scale.run ops u ++ Scale.run ops v := by
  induction ops generalizing u v with
  | nil => rfl
  | cons o os ih => rw [Scale.run,Scale.run,Scale.run,List.flatMap_append,ih]

theorem sum (u v : Word) (x y : Digit) :
    degree (u ++ v) x y=degree u x y+degree v x y := by
  induction u with
  | nil =>
    rw [List.nil_append,degree.nil]
    exact (show ∀x : Digit,x=0+x by decide) _
  | cons i u ih =>
    have f (a b c : Digit) : a+(b+c)=a+b+c := by decide +revert
    cases i
    · rw [List.cons_append,degree.left,degree.left,ih,f]
    rw [List.cons_append,degree.right,degree.right,ih,f]

theorem joins (ops : List Op) (u v : Word) (x y : Digit) :
    degree (Scale.run ops (u ++ v)) x y=degree (Scale.run ops u) x y+degree (Scale.run ops v) x y := by
  rw [joined,sum]

def code (ops : List Op) (i : Bool) := Scale.run ops [i]

theorem separate (ops : List Op) : Separates (code ops false) (code ops true) := by
  induction ops with
  | nil => exact Independent.separates (by unfold Independent;decide)
  | cons o os ih =>
    intro x y l r
    apply ih
    all_goals
      cases o
      · first | exact r | exact l
      · change degree (Scale.run os [false]) x y=0 at l
        change degree (Scale.run os ([false] ++ [true])) x y=0 at r
        rw [joins,l] at r
        first | exact l | exact (show ∀a : Digit,0+a=0 → a=0 by decide) _ r
      · change degree (Scale.run os (([false] ++ [true]) ++ ([false] ++ [true]))) x y=0 at l
        change degree (Scale.run os (([false] ++ [true]) ++ [false])) x y=0 at r
        rw [joins,joins] at l r
        have e (i j : Digit) : i+j+(i+j)=0 → i+j+i=0 → i=0 ∧ j=0 := by decide +revert
        first | exact (e _ _ l r).1 | exact (e _ _ l r).2

theorem expansion (o : Op) (w : Word) : w.length≤(w.flatMap (subst o)).length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    have s : 0<(subst o i).length := by cases o <;> cases i <;> decide
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem wide (ops : List Op) (w : Word) : w.length≤(Scale.run ops w).length := by
  induction ops generalizing w with
  | nil => exact Nat.le_refl _
  | cons o os ih => exact Nat.le_trans (expansion o w) (ih _)

theorem grows (ops : List Op) (h : ∃o,o ∈ ops ∧ o≠.swap) :
    2<(code ops false).length+(code ops true).length := by
  induction ops with
  | nil => simp at h
  | cons o os ih =>
    cases o
    · have j : ∃o,o ∈ os ∧ o≠.swap := by
        obtain ⟨o,s,d⟩ := h
        exact ⟨o,(List.mem_cons.mp s).resolve_left d,d⟩
      change 2<(code os true).length+(code os false).length
      rw [Nat.add_comm]
      exact ih j
    · change 2<(Scale.run os [false]).length+(Scale.run os [false,true]).length
      exact Nat.lt_of_lt_of_le (by decide : 2<1+2)
        (Nat.add_le_add (wide os [false]) (wide os [false,true]))
    · change 2<(Scale.run os [false,true,false,true]).length+(Scale.run os [false,true,false]).length
      exact Nat.lt_of_lt_of_le (by decide : 2<4+3)
        (Nat.add_le_add (wide os [false,true,false,true]) (wide os [false,true,false]))

theorem irreversible (ops : List Op) (h : ∃o,o ∈ ops ∧ o≠.swap) (s a b : Tape)
    (z : a ++ b≠b ++ a) : ¬ Inverts s a b (code ops false) (code ops true) :=
  obstruction (separate _) (grows _ h) z

theorem literal (w : Word) : expand [0] [2] w=Calls.Tail.Mirror.Carry.Ribbon.tape w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (if i then ([2] : Tape) else [0]) ++ expand [0] [2] w=Calls.Tail.Mirror.Carry.Ribbon.tape (i::w)
    rw [ih]
    cases i <;> rfl

/-- Even the two singleton inputs exclude a transparent decoder on
the literal Ribbon alphabet after any use of Add or Mix. -/
theorem noDecoder (ops : List Op) (h : ∃o,o ∈ ops ∧ o≠.swap) (s : Tape) :
    ¬ ∀w,Sends s (Calls.Tail.Mirror.Carry.Ribbon.tape (Scale.run ops w)) s (Calls.Tail.Mirror.Carry.Ribbon.tape w) := by
  intro q
  apply irreversible ops h s [0] [2] (by decide)
  rw [Inverts,literal,literal]
  exact ⟨q [false],q [true]⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ribbon
