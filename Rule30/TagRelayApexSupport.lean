import Rule30.TagRelayApexReturn

/-! Each installed command uses only a finite western suffix of its
continuation. The exact extension equals the return time. -/
namespace Rule30.TagRelay.Apex
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fir (view)

variable {x y : Row} {j : Int}

theorem carry_same (k : Nat) (l : j<0)
    (h : ∀r : Int,j+23*↑k≤r → r<0 → x r=y r) : carry k x j=carry k y j := by
  unfold carry
  induction k generalizing j with
  | zero => exact h _ (by omega) l
  | succ k ih =>
    rw [Home.Sixteen.build,Home.Sixteen.build]
    apply Home.Sixteen.same _ l
    intro t p q
    exact ih q (fun r a b => h r (by omega) b)

theorem load_same (_l : j<0) (h : ∀r : Int,j+1307≤r → r<0 → x r=y r) :
    load x j=load y j := by
  rw [load,load,feed,feed]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro v a _
    rw [view,view,Home.cold,Home.cold]
    split
    · apply Birch.sameUnder _ _ _ _ (by omega)
      intro r b c
      rw [view,view]
      exact h _ (by omega) (by omega)
    rfl
  rfl

theorem arm_same (r : Receiver) (n : Nat)
    (h : ∀u : Int,j+1736+9*↑n+↑r.width≤u → u<0 → x u=y u) :
    r.arm plan west n x j=r.arm plan west n y j := by
  rw [Receiver.arm,Receiver.arm]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro v a _
    rw [Receiver.aim,Receiver.aim,view,view,Receiver.panel,Receiver.panel]
    split
    · rw [Receiver.bottom,Receiver.bottom]
      apply Birch.sameUnder _ _ _ _ (by omega)
      intro t b c
      rw [view,view]
      have e : plan.rail n= -1736-9*↑n := rfl
      exact h _ (by omega) (by omega)
    rfl
  rfl

theorem route_same (r : Receiver) (n : Nat) (l : j<0)
    (h : ∀u : Int,j+3043+9*↑n+↑r.width≤u → u<0 → x u=y u) :
    route r n x j=route r n y j := by
  apply load_same l
  intro t a _
  apply arm_same
  exact fun u b c => h u (by omega) c

theorem Finish.cut (f : Finish) (l : j<0)
    (h : ∀r : Int,j+369≤r → r<0 → x r=y r) : f.west x j=f.west y j :=
  f.agrees (n:=(-j-369).toNat) (fun r a b => h r (by omega) b) j (by omega) l

theorem Finish.same (f : Finish) (k : Nat) (l : j<0)
    (h : ∀r : Int,j+↑(period k)≤r → r<0 → x r=y r) :
    f.issue k x j=f.issue k y j := by
  apply route_same reader (distance k) l
  intro t a b
  apply f.cut b
  intro u c d
  apply carry_same k d
  intro r v z
  have e : reader.width=1661 := rfl
  exact h r (by unfold distance period at *;omega) z

theorem issue_same (k : Nat) (l : j<0)
    (h : ∀r : Int,j+↑(period k)≤r → r<0 → x r=y r) :
    issue k x j=issue k y j := home.same k l h

end Rule30.TagRelay.Apex
