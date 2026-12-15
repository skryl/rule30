import Rule30.CompassBellCrestSelectorCarryStart

/-!
A forward difference of order i supplies a state at stage i.
Its next difference depends on the fresh high site exactly
when the state is high, from the second stage onward.
-/
namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

def state (x : Row) (u : Tape) (t : Nat) :=
  drop u.length (trace (attach x u) (ray u.length)) t

theorem separate (m : Nat) (f g : Signal) :
    add (drop m f) (drop m g)=drop m (add f g) := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [drop,drop,ih,drop]
    have h : add (diff f) (diff g)=diff (add f g) := by
      funext t
      rw [add,diff,diff,diff,add,add]
      exact (show ∀ a b c d : Bool,((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) by decide)
        _ _ _ _
    rw [h]

theorem alternate (m : Nat) (x : Row) (j : Int) (t : Nat) :
    drop m (zeros x j) t=(drop m (trace x j) t ^^ decide (m=0)) := by
  cases m with
  | zero => rw [decide_eq_true rfl,Bool.xor_true];rfl
  | succ m =>
    have e : diff (zeros x j)=diff (trace x j) := by
      funext n
      rw [diff,diff,zeros,zeros,trace,trace]
      exact (show ∀ a b : Bool,(!a ^^ !b)=(a ^^ b) by decide) _ _
    rw [drop,drop,e,decide_eq_false (by omega),Bool.xor_false]

theorem exchange (x : Row) (u : Tape) (b : Bool) (t : Nat) :
    (state x (u++[(false,b)]) t ^^ state x (u++[(true,b)]) t)=
      (state x u t ^^ decide (u.length=0)) := by
  simp only [state,List.length_append,List.length_singleton,step,toggle_high x u [] b]
  rw [show ∀ f g : Signal,(f t ^^ g t)=add f g t from fun _ _ => rfl,
    separate,edge,drop,integrate,alternate]
  have e := common x u [(false,b)] []
  rw [List.append_nil] at e
  have z : trace (attach x (u++[(false,b)])) (ray u.length)=trace (attach x u) (ray u.length) := by
    funext n
    exact e.later n _ (by omega)
  rw [z]

theorem inspect (x : Row) (u : Tape) (k t : Nat) (e : u.length=2^k) :
    state x u t=(frame (attach x u) t (ray u.length) ^^
      frame (attach x u) (t+u.length) (ray u.length)) := by
  rw [state,e,double];rfl

end Rule30.HiddenTile.Selector.Cascade
