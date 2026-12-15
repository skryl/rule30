import Rule30.HiddenTileHollyReturn

/-! The current control block consumes exactly 69,537 new
sites. No later table can alter its installed part. -/
namespace Rule30.HiddenTile.Holly.Home
open Fir (view)
open Routing.Op (LeftEq)

variable {x y : Row} {i : Int}

theorem batchSame (qs : List Nat) (a : qs.all guard=true) (l : i<0)
    (h : ∀k,i+19*↑qs.length≤k → k<0 → x k=y k) :
    batch qs x i=batch qs y i := by
  induction qs generalizing i with
  | nil =>
    rw [batch,batch]
    exact h _ (by simp) l
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at a
    rw [batch,batch]
    apply Twig.opSame (shielded a.1) l
    intro k p u
    change i+↑(19:Nat)≤k at p
    apply ih a.2 u
    intro r b c
    rw [List.length_cons] at h
    exact h _ (by omega) c

theorem loadSame (ks : Code) (l : i<0)
    (h : ∀k,i+19*↑(cost ks)≤k → k<0 → x k=y k) :
    load ks x i=load ks y i := by
  induction ks generalizing i with
  | nil =>
    rw [load,load]
    exact h _ (by simp [cost]) l
  | cons k ks ih =>
    rw [load,load]
    apply batchSame _ (Holly.safe k) l
    intro j p u
    apply ih u
    intro r b c
    rw [cost] at h
    exact h _ (by omega) c

theorem armSame (n : Nat)
    (h : ∀k,i+833+9*↑n≤k → k<0 → x k=y k) :
    arm n x i=arm n y i := by
  rw [arm,arm]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro j p _
    rw [target,target,view,view,panel,panel]
    split
    · rw [bottom,bottom]
      apply Birch.sameUnder _ _ _ _ (by omega)
      intro t b c
      rw [view,view]
      apply h _ (by unfold rail at b;omega) (by omega)
    rfl
  rfl

theorem turnSame (f : Map) (l : i<0)
    (h : ∀k,i+69537≤k → k<0 → x k=y k) :
    turn f x i=turn f y i := by
  rw [turn,turn,issue,issue,Launch,Launch]
  apply batchSame send outgoing l
  intro j p _
  change i+19*↑(25:Nat)≤j at p
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t a b
    rw [view,view]
    apply armSame 5752
    intro u c d
    apply batchSame land incoming d
    intro v e g
    change u+19*↑(7:Nat)≤v at e
    apply loadSame (operations (control f)) g
    rw [operations.cost]
    intro k r s
    exact h _ (by omega) s
  rfl

end Rule30.HiddenTile.Holly.Home
