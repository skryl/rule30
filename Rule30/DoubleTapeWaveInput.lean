import Rule30.DoubleTapeWaveChannel

/-! The channel on finite inputs with fixed periodic tails.
Padding can be shared by any sufficiently small operand and date.
Changing the geometric endpoint alone toggles the command. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
open Ruler
open Direction.Cascade (timed leftPeriod)
set_option Elab.async false

def budget (b n : Nat) := 51308*((Direction.Cascade.width b+505*n+1)/100+1)
def source (d b n m : Nat) := mounted (timed (operand b) n m) n d
def point (d n m : Nat) := Direction.Cascade.slot n m+8*d

theorem budget.enough (b n : Nat) : Enough (budget b n) b n := by
  unfold Enough budget
  omega

theorem source.receive (d b n m : Nat) (e : Enough d b n) (le : n≤m) :
    Received (source d b n m) d (decide (n=m ∧ b=0)) :=
  e.receive (timed.ready _ _ _) le

theorem source.accepts (b n m : Nat) (le : n≤m) :
    accepted (source (budget b n) b n m) ↔ n=m ∧ b=0 :=
  (source.receive _ _ _ _ (budget.enough b n) le).2.2.2.trans (by simp)

private theorem periodic {x : Row} {a : Int} (h : ∀ i, x (i+a)=x i) (n : Nat) (i : Int) :
    x (i-a*n)=x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←h (i-a*↑(n+1:Nat)),Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,
      show i-(a*n+a)+a=i-a*n by omega,ih]

theorem source.patch (c b n m : Nat) (e : Enough (51308*c) b n) :
    let d := 51308*c
    (∀ i<0, source d b n m i=leftPeriod i) ∧
    (∀ i>point d n m, source d b n m i=stock 1928 i) := by
  have place (i : Int) :
      source (51308*c) b n m i=Direction.Cascade.panel b n m (i-410464*c) := by
    rw [source,mounted,shift,Direction.Cascade.panel,shift,
      show i+(8080*n-8*↑(51308*c:Nat))=i-410464*c+8080*n by omega]
    rfl
  obtain ⟨low,high⟩ := Direction.Cascade.panel.patch b n m
  dsimp only
  constructor
  · intro i hi
    rw [place,low _ (by unfold Enough at e;omega),
      show i-410464*c=i-4064*↑(101*c:Nat) by omega,periodic Direction.Cascade.leftPeriod.fixed]
  intro i hi
  rw [place,high _ (by unfold point at hi;omega),
    show i-410464*c=i-101*↑(4064*c:Nat) by omega,periodic Direction.Cascade.rightPeriod.fixed]

theorem source.toggle (d b n m : Nat) (e : Enough d b n) (lt : n<m) :
    let x := source d b n m
    let i := point d n n
    let y := clear x i
    x i=true ∧ y i=false ∧ (∀ j≠i, y j=x j) ∧
    Received x d false ∧ Received y d (decide (b=0)) ∧
    ∀ t<finish d, run x t 0=run y t 0 := by
  obtain ⟨set,armed⟩ := timed.shorten (operand b) n m lt
  let x := source d b n m
  let i := point d n n
  have pair := source.receive d b n m e (Nat.le_of_lt lt)
  have changed := e.receive armed (Nat.le_refl n)
  have moveEdit : mounted (clear (timed (operand b) n m) (Direction.Cascade.marker (2*n))) n d=
      clear x i := by
    funext u
    unfold x source mounted shift clear
    simp only [show u+(8080*n-8*d)=Direction.Cascade.marker (2*n) ↔ u=i by
      unfold i point Direction.Cascade.slot;omega]
  rw [moveEdit,decide_eq_decide.mpr (by omega : n=n ∧ b=0 ↔ b=0)] at changed
  rw [decide_eq_false (by omega : ¬(n=m ∧ b=0))] at pair
  refine ⟨?_,if_pos rfl,fun _ ne => if_neg ne,pair,changed,?_⟩
  · rw [source,mounted,shift,point,Direction.Cascade.slot,
      show Direction.Cascade.marker (2*n)-8080*n+8*d+(8080*n-8*d)=
        Direction.Cascade.marker (2*n) by omega]
    exact set
  intro t ht
  exact (pair.2.1 _ ht).trans (changed.2.1 _ ht).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
