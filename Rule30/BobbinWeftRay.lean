import Rule30.BobbinWeftLane

/-! A literal cell witness on unedited runs. Compare two payloads
of equal length at corresponding launches (physical times can differ).
An opposite bit yields an exact rightmost difference, regardless of
the other payload bits. It remains rightmost on the same ray. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
set_option Elab.async false
set_option maxRecDepth 12000

private theorem shifted (j : Nat) (w : Word) :
    age j w=2^j+2^(j+1)*(body w+2) := by
  rw [age,Nat.pow_succ,Nat.mul_assoc]
  rw [show 2*body w+5=1+2*(body w+2) by omega,Nat.mul_add,Nat.mul_one]

theorem signal (c : Clock) (j : Nat) (b : Bool) (u : Word) :
    c.row (age j (b::u)) (c.tap (j+1))=
      (c.row (2^j) (c.tap (j+1)) ^^ (!b)) ∧
    ∀ i>c.tap (j+1),c.row (age j (b::u)) i=c.row (2^j) i := by
  rw [shifted,c.stride]
  refine ⟨?_,c.periodic _ _ _⟩
  have d : decide ((body (b::u)+2)%2=1)=(!b) := by
    rw [body]
    cases b
    · exact decide_eq_true (by simp only [Bool.toNat_false];omega)
    exact decide_eq_false (by simp only [Bool.toNat_true];omega)
  rw [d]

theorem difference (c : Clock) (j : Nat) {b d : Bool} (h : b≠d) (u v : Word) :
    Rightmost (c.row (age j (b::u))) (c.row (age j (d::v))) (c.tap (j+1)) := by
  have e := signal c j b u
  have f := signal c j d v
  refine ⟨?_,fun i l => (e.2 i l).trans (f.2 i l).symm⟩
  rw [e.1,f.1]
  cases b <;> cases d <;> cases c.row (2^j) (c.tap (j+1)) <;> simp_all only [ne_eq,
    not_true_eq_false, Bool.not_false,Bool.not_true,Bool.xor_true,Bool.xor_false,
    Bool.true_eq_false,Bool.false_eq_true,not_false_eq_true]

variable (p : Task) (x y z : Word)

def Distinct (j : Nat) := ∀ t,Rightmost (Ruler.frame (view p x y j) t) (Ruler.frame (view p x z j) t)
  ((rig p x y.length).baseClock.tap (j+1))

theorem separate (e : p.accept x=false) (m : y.length=z.length)
    {j : Nat} {b d : Bool} (a : Head p x y j b) (f : Head p x z j d) (h : b≠d) :
    Distinct p x y z j := by
  obtain ⟨u,r⟩ := a
  obtain ⟨v,s⟩ := f
  intro t
  apply Ruler.front
  rw [canonical _ _ _ (forever p x y e _),canonical _ _ _ (forever p x z e _),r,s,←m]
  exact difference _ _ h _ _

theorem contrast (mode : p.raw=false) (e : p.accept x=false) (m : y.length=z.length)
    {i : Nat} {b d : Bool} (a : (data p x y)[i]?=some b)
    (f : (data p x z)[i]?=some d) (h : b≠d) (r : Nat) :
    Distinct p x y z (choose p x y i r) ∧ Distinct p x y z (answer p x y i r) := by
  have q := real p x y mode e a r
  have w := real p x z mode e f r
  have j : choose p x z i r=choose p x y i r := by unfold choose entry launch;rw [m]
  have k : answer p x z i r=answer p x y i r := by unfold answer entry launch;rw [m]
  dsimp only at w
  rw [j,k] at w
  exact ⟨separate _ _ _ _ e m q.2.1 w.2.1 h,separate _ _ _ _ e m q.2.2.1 w.2.2.1 h⟩

end Rule30.ForwardLoom.Bobbin.Weft
