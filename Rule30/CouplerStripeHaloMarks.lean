import Rule30.CouplerStripeHaloGrowth

/-! Both end marks are intrinsic defects of an unchanged periodic
exterior. The four-bit instruction sits at the left mark. The span
is the distance between actual defect sites. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Coupler.Stripe (First)

def Near (x y : Row) (n : Int) := ∀i≤n,x i=y i

def Mark (x : Row) (i : Nat) (c d : Bool) : Prop :=
  (∀j≤(2:Int)*↑i,x j=stripe j) ∧ x (2*↑i+1)=false ∧ x (2*↑i+2)=false ∧
  x (2*↑i+3)=c ∧ x (2*↑i+4)=d

def Span (x : Row) (n : Nat) : Prop := ∃a r : Nat,
  First x stripe a ∧ Rim x r ∧ r=a+n

variable {x y : Row} {r i m n : Nat} {c d : Bool} {v : Word} {b : Int}

theorem Near.after (h : Near x y b) (t : Nat) :
    Near (run x t) (run y t) (b-↑t) := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    intro j l
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Mark.first (h : Mark x i c d) : First x stripe (2*↑i+2) := by
  constructor
  · intro j l
    by_cases e : j≤2*↑i
    · exact h.1 _ e
    rw [show j=2*↑i+1 by omega,h.2.1,low]
  rw [h.2.2.1,alternating.two,high]
  decide

theorem Mark.span (h : Mark x i c d) (g : Rim x r) (l : r=2*i+2+n) :
    Span x n := by
  refine ⟨2*i+2,r,?_,g,l⟩
  rw [show (↑(2*i+2:Nat):Int)=2*↑i+2 by omega]
  exact h.first

theorem Span.unique (p : Span x m) (q : Span x n) : m=n := by
  obtain ⟨i,s,h,b,e⟩ := p
  obtain ⟨j,t,g,c,d⟩ := q
  have a : i=j := by
    rcases Nat.lt_trichotomy i j with f|f|f
    · exact False.elim (h.2 (g.1 _ (by omega)))
    · exact f
    exact False.elim (g.2 (h.1 _ (by omega)))
  have z : s=t := by
    rcases Nat.lt_trichotomy s t with f|f|f
    · exact False.elim (c.1 (b.2 _ (by omega)))
    · exact f
    exact False.elim (b.1 (c.2 _ (by omega)))
  omega

theorem markOfPair (p : Paint y i v) (e : Pair v c d) (h : Near x y b)
    (l : 2*↑i+4≤b) : Mark x i c d := by
  have z (k : Nat) (a : k≤3) : x (2*↑i+1+↑k)=atBit v k :=
    (h _ (by omega)).trans (p.2 _)
  refine ⟨fun j f => (h _ (by omega)).trans (p.1 j f),?_,?_,?_,?_⟩
  · simpa using (z 0 (by decide)).trans e.1.1
  · rw [show (2:Int)*↑i+2=2*↑i+1+↑(1:Nat) by omega,z 1 (by decide),e.1.2]
  · rw [show (2:Int)*↑i+3=2*↑i+1+↑(2:Nat) by omega,z 2 (by decide),e.2.1]
  rw [show (2:Int)*↑i+4=2*↑i+1+↑(3:Nat) by omega,z 3 (by decide),e.2.2]

private def clip (x : Row) (a : Int) : Nat → Word
  | 0 => []
  | k+1 => x a::clip x (a+1) k

private theorem atClip (x : Row) (a : Int) {k j : Nat} (l : j<k) :
    atBit (clip x a k) j=x (a+↑j) := by
  induction k generalizing a j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [clip,atBit]
    | succ j =>
      rw [clip,atBit,ih _ (by omega),show a+1+↑j=a+↑(j+1:Nat) by omega]

theorem Start.approx (h : Start x r) (n : Nat) :
    ∃w : Word,normal w ∧ Near x (seed w) n := by
  refine ⟨clip x 1 (n+1),?_,?_⟩
  · have a := h.2.first.2
    rw [show stripe 1=false by decide] at a
    cases b : x 1 with
    | false => contradiction
    | true => rw [clip,b];rfl
  intro j l
  by_cases p : j≤0
  · rw [seed,if_pos p,h.2.first.1 _ (by omega)]
  rw [seed,if_neg p,atClip _ _ (by omega),show 1+↑(j-1).toNat=j by omega]

end Rule30.WriteChain.Halo
