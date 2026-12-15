import Rule30.DoubleRelayRateSwitch

/-!
At each pair of rounds, assign one physical site to either bit.
That bit selects an increment, the amount for both subsequent
shared instructions, and the final alarm if left alone.
-/
namespace Rule30.Two.RelayRate
open Recurrent Feedback.Wall
open Choice (board center)
open Choice.Index (tag)
open RelayAlt (odd)

def branch (w : Nat) (b : Bool) := config .branch b (rate b w) 0

theorem totals (w : Nat) :
    branch w false=⟨.branch,2*w,0⟩ ∧ branch w true=⟨.branch,0,3*w⟩ := by
  simp [branch,config,value]

theorem makes_larger (w : Nat) (h : 3<w) :
    (branch w false).x+(branch w false).y <
      (branch (w-1) true).x+(branch (w-1) true).y := by
  rw [(totals _).1,(totals _).2];simp;omega

def site (q pad : Nat) := center (mid q).left pad-168

def assign (z : Row) (q pad : Nat) (v : Bool) : Row := fun i =>
  if i=site q pad then v else run z 524 i

theorem single (z : Row) (q pad : Nat) (i : Int) :
    assign z q pad false i≠assign z q pad true i ↔ i=site q pad := by
  unfold assign;split <;> simp_all

theorem odd_direction (u : Bool) (q : Nat) : direction u q=(!u) := by
  rw [direction,odd,decide_eq_true (by omega),Bool.xor_true]

variable {x y b q : Nat} {g u : Bool} {z : Row}

theorem Live.raw (o : Live x y g (mid q) u z) : run z 524 (site q (padding x y))=u := by
  obtain ⟨r,t,rfl⟩ := o.physical
  have n : (mid q).left=(target q).left+1 := height q
  rw [n] at t ⊢
  have h := (t.tape.chosen false).1
  rw [Ferry.payRow,if_neg (by decide),Bool.xor_false,o.later.raw,n,Ferry.Job.a,
    show (mid q).turns=2*q+1 by rw [mid,Stage.turns];omega,
    ← direction,odd_direction] at h
  rw [site,n,h]
  cases u <;> simp [Choice.code,Line.choose]

theorem Live.assigned (o : Live x y g (mid q) u z) (v : Bool) :
    assign z q (padding x y) v=change z q (padding x y) (u ^^ v) := by
  funext i
  unfold assign
  split
  · rename_i e;subst i
    have h := o.raw
    cases u <;> cases v <;> simp only [change,Bool.false_xor,Bool.true_xor,Bool.not_true,
      Bool.not_false,if_true,Bool.false_eq_true,if_false,toggle,site] at h ⊢ <;> simp [h]
  rename_i e
  unfold site at e
  unfold change;split <;> simp [toggle,e]

theorem Live.select (o : Live x y g (mid q) u z) (v : Bool)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let a := assign z q (padding x y) v
    current a b=some (add q (!v)) ∧
    current (run a 1) b=some (Two.step program (add q (!v))) ∧
    Live x y g (target q) v (run a 516) ∧
    (∀ t, detector.fires (run a t) ↔
      524+t=Choice.time (mid q).left (padding x y) ∧ v=false) := by
  have p := o.choose (u ^^ v) hb
  dsimp only at p ⊢
  rw [← o.assigned,show (u ^^ (u ^^ v))=v by cases u <;> cases v <;> rfl,odd_direction] at p
  exact ⟨p.1,p.2.1,p.2.2.2.2⟩

def delay (q j : Nat) := 516+(1040*((target q).left-base (j+1))+4)

def reads (a : Row) (b pad q j : Nat) (v : Bool) :=
  let z := run a (delay q j)
  let c := center (base (j+1)) pad
  current z b=some (branch (j+1) v) ∧ z (c+72)=v ∧ z (c+74)=v

theorem Live.subsequent (o : Live x y g (mid q) u z) (v : Bool)
    (h : 2*q+2≤gap x y) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b)
    (j : Nat) (l : j≤2*q) :
    reads (assign z q (padding x y) v) b (padding x y) q j (v ^^ odd j) := by
  have p := (o.select v hb).2.2.1
  have n := mono (show j+1≤2*q+1 by omega)
  unfold reads delay;dsimp only
  rw [run_add]
  exact p.branch j (by omega) (by rw [target_left];omega) hb

def fork (x y q : Nat) (g v : Bool) :=
  assign (run (install x y g) (1040*pass x y (mid q))) q (padding x y) v

theorem decisive (x y q : Nat) (g v : Bool) (h : 2*q+2≤gap x y)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let a := fork x y q g v
    current a b=some (add q (!v)) ∧
    current (run a 1) b=some (Two.step program (add q (!v))) ∧
    (∀ j≤2*q, reads a b (padding x y) q j (v ^^ odd j)) ∧
    (detector.eventually a ↔ v=false) := by
  have o := enter (legal q h) (later q) g
  obtain ⟨p,k,_,r⟩ := o.select v hb
  refine ⟨p,k,o.subsequent v h hb,?_⟩
  constructor
  · rintro ⟨t,a0⟩;exact ((r t).mp a0).2
  intro u0
  exact ⟨_,(r (Choice.time (mid q).left (padding x y)-524)).mpr
    ⟨by rw [height,Choice.later];omega,u0⟩⟩

end Rule30.Two.RelayRate
