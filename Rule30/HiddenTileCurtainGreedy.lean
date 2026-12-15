import Rule30.HiddenTileCurtainPad

/-!
A deterministic padding rule. Test the short branch on a copy of
the upper suffix. Use the middle branch if the short branch can
give a premature hit. The branch decisions see no payload.
-/
namespace Rule30.HiddenTile.Curtain
open Pace
open Restart (gap edge Matches)

variable {m : Nat} {x y : Row} {bs : List Piece} {a : Bool}

theorem Printed.congr (p : Printed y m bs) (eq : Matches x y m) : Printed x m bs := by
  refine ⟨?_,?_⟩
  · apply Balance.cold
    have g := p.1
    rw [←List.append_nil bs] at g
    intro i hi
    rw [eq _ (by unfold entry top;omega)]
    exact Balance.strip g i hi
  intro i hi
  rw [eq _ (by unfold entry top;omega)]
  exact p.2 i hi

def Protected (m : Nat) (bs : List Piece) :=
  ∀ {x : Row} {a : Bool}, Track x m → Printed (run x (gap m)) m (bs++[select a]) →
    ¬Warn x m (lower m bs)

theorem start (m : Nat) : Protected m [] := by
  intro _ _ _ _ bad
  obtain ⟨t,_,e,s,_⟩ := bad
  unfold lower entry top site edge at *
  rw [width] at s
  omega

def trial (m : Nat) (bs : List Piece) (a : Bool) :=
  model m (copy m ((bs++[select a])++[select true]))

theorem valid (m : Nat) (bs : List Piece) (a : Bool) :
    Printed (run (trial m bs a) (gap m)) m ((bs++[select a])++[select true]) :=
  (printed _ _).congr (reached _ _)

theorem ahead (m : Nat) (bs : List Piece) (a : Bool) :
    Printed (run (trial m bs a) (gap m)) m (bs++[select a]) := (valid m bs a).trim

def pick (m : Nat) (bs : List Piece) :=
  test (trial m bs false) m (lower m (bs++[select false]))

theorem preferred (h : Protected m bs) :
    ¬Warn (trial m bs (pick m bs)) m (lower m (bs++[select (pick m bs)])) := by
  cases e : pick m bs with
  | false => exact fun bad => Bool.false_ne_true (e.symm.trans (tested.mpr bad))
  | true =>
    have f := ahead m bs false
    have g := ahead m bs true
    have l : Track (trial m bs false) m := modeled _ _
    have r : Track (trial m bs true) m := modeled _ _
    apply choose (k:=lower m (bs++[select false])) (j:=lower m bs-1) l r (by unfold lower entry;omega)
      (fun i lo => shared f g i (by omega)) (apart f g)
    · rw [Int.sub_add_cancel]
      exact h l f
    · rw [Int.sub_add_cancel]
      exact h r g
    · unfold lower
      rw [width_append,show width [select false]=54 by rfl]
      omega
    · unfold lower
      rw [width_append,show width [select true]=78 by rfl]
      omega
    exact tested.mp e

theorem next (h : Protected m bs) : Protected m (bs++[select (pick m bs)]) := by
  intro x a tr p bad
  apply preferred h
  exact transfer tr (modeled _ _) (shared p (valid _ _ _)) bad

def controls (v : List Bool) := v.map select
def grow (m : Nat) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let v := grow m n
    v++[pick m (controls v)]

theorem guarded (m n : Nat) :
    (grow m n).length=n ∧ Protected m (controls (grow m n)) := by
  induction n with
  | zero => exact ⟨rfl,start m⟩
  | succ n ih =>
    rw [grow]
    exact ⟨by simp [ih.1],by
      rw [controls,List.map_append]
      exact next ih.2⟩

end Rule30.HiddenTile.Curtain
