import Rule30.DoubleRelayOrbitCount

/-!
A physical dependency across visits. Reversing the newly written A alone
changes every later load on that tap. In particular it reverses the
decision to toggle B on every later visit. The control field is untouched.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Rig
open Ruler

variable (c : Rig)

def gap (i : Nat) := c.p*2^i
def event (i m : Nat) := c.view (2^i*m) i
def result (i m : Nat) := c.written (2^i*m) i
def reverse (i m : Nat) := Recurrent.toggle (c.result i m) 0
def wait (i n : Nat) := c.gap i*(n+1)-delay (c.side i)
def again (i m n : Nat) := frame (c.reverse i m) (c.wait i n)
def changeB (x : Row) (d : Bool) := B x ^^ B (output x d)

theorem wires (i m : Nat) :
    c.event i m (port (c.side i))=c.sense i ∧
    A (c.result i m)=(A (c.event i m) ^^ c.sense i) ∧
    B (c.result i m)=receive (c.event i m) (c.side i) (c.sense i) :=
  ⟨(c.gate i m).input,(c.gate i m).act⟩

theorem reload (i m : Nat) :
    A (c.event i (m+1))=(A (c.result i m) ^^ !c.sense i) := by
  rw [(c.wires i m).2.1,event,event,c.input,c.input]
  have v : decide ((m+1)%2=1)=(!decide (m%2=1)) := by
    by_cases e : m%2=1
    · simp [e,show ¬(m+1)%2=1 by omega]
    simp [e,show (m+1)%2=1 by omega]
  rw [v]
  exact (show ∀ u d r : Bool, (!u ^^ !d)=(((u ^^ !d) ^^ r) ^^ !r) by decide) _ _ _

private theorem turn (i m t : Nat) (j : Int) :
    frame (c.event i m) t j=
      frame c.x (c.p*(2^i*m)+c.arrival i+t) (j+c.tap i) := by
  have g : c.event i m=fun s =>
      frame c.x (c.p*(2^i*m)+c.arrival i) (s-(-c.tap i)) := by
    funext s
    rw [event,view,phase,Ruler.add,show s-(-c.tap i)=s+c.tap i by omega]
  rw [g,Ruler.add c.x (c.p*(2^i*m)+c.arrival i),frame,Recurrent.translate,frame]
  congr 1;omega

theorem align (h : 3≤c.p) (i m n : Nat) :
    frame (c.result i m) (c.wait i n)=c.event i (m+(n+1)) := by
  have g : delay (c.side i)≤c.gap i*(n+1) := by
    have r : delay (c.side i)≤3 := by cases c.side i <;> decide
    have w : c.p≤c.gap i := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact Nat.le_trans (by omega : delay (c.side i)≤c.gap i) (Nat.le_mul_of_pos_right _ (by omega))
  have e : c.result i m=frame (c.event i m) (delay (c.side i)) := rfl
  funext j
  rw [e,←Ruler.add,wait,Nat.add_sub_of_le g,c.turn]
  have t := c.turn i (m+(n+1)) 0 j
  rw [Ruler.origin,Nat.add_zero] at t
  rw [t,Nat.mul_add (2^i),Nat.mul_add c.p,←Nat.mul_assoc c.p (2^i) (n+1),gap]
  congr 1;omega

private theorem effect {x y : Row} {d q : Bool} (a : Gate x d q)
    (b : Gate y d q) (f : A x=(!A y)) :
    A (output x d)=(!A (output y d)) ∧ changeB x d=(!changeB y d) := by
  rw [changeB,changeB,a.act.1,b.act.1,a.act.2,b.act.2,receive,receive,f]
  exact (show ∀ t u v d q : Bool, (!t ^^ q)=(!(t ^^ q)) ∧
    (u ^^ (u ^^ (if d then !t else !t ^^ q)))=
      (!(v ^^ (v ^^ (if d then t else t ^^ q)))) by decide) _ _ _ _ _

/-- Any later visit after a single edit to the output, including
unboundedly late visits. B can change between visits. The comparison
concerns the actual change to B during the gate, so preexisting
differences on B do not explain it. -/
theorem feedback (h : 3≤c.p) (i m n : Nat) :
    let u := c.again i m n
    let v := c.event i (m+(n+1))
    let d := c.side i
    Rightmost u v 0 ∧ Gate u d (c.sense i) ∧
    A u=(!A v) ∧ A (output u d)=(!A (output v d)) ∧
    changeB u d=(!changeB v d) := by
  have a : Rightmost (c.reverse i m) (c.result i m) 0 := by
    refine ⟨(Recurrent.toggle_one _ _ _).mpr rfl,?_⟩
    intro j hj
    rw [reverse,Recurrent.toggle,if_neg (by omega)]
  have r := Ruler.front a (c.wait i n)
  rw [c.align h] at r
  have s : Gate (c.event i (m+(n+1))) (c.side i) (c.sense i) := c.gate _ _
  have t : Gate (c.again i m n) (c.side i) (c.sense i) := by
    intro j hj
    exact (s j hj).trans (r.2 _ (by omega)).symm
  have v : A (c.again i m n)=(!A (c.event i (m+(n+1)))) :=
    (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ r.1
  exact ⟨r,t,v,effect t s v⟩

end Rule30.Two.SignedRelay.Restore.Orbit.Rig
