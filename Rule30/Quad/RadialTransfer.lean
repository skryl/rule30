import Rule30.Quad.Radial
import Rule30.Front

/-!
Every pair of visits includes a transfer. At stride one, the result
of this gate complements the previous bit at the same physical site.
A single diagnostic replacement changes the immediate answer, all the
readings on the flight and the returned operand. The outer rays agree
throughout both evolutions.
-/
namespace Rule30.Quad.Radial

def put (x : Row) (i : Int) (b : Bool) : Row :=
  fun j => if j=i then b else x j

variable {x : Row} {j : Int} {d : Nat}

theorem Ready.replace (h : Ready x j d) {i : Int} (lt : j<i) (b : Bool) :
    Ready (put x i b) j d := by
  intro n
  rw [put,if_neg (by omega)]
  exact h n

theorem protects (x : Row) (j : Int) (b : Bool) (t : Nat) :
    ∀ i>j+↑t, run (put x j b) t i=run x t i := by
  by_cases e : b=x j
  · have q : put x j b=x := by
      funext i
      by_cases m : i=j
      · rw [put,if_pos m,e,m]
      rw [put,if_neg m]
    rw [q]
    exact fun _ _ => rfl
  have r : Rightmost (put x j b) x j := by
    constructor
    · rwa [put,if_pos rfl]
    intro i hi
    rw [put,if_neg (by omega)]
  exact (r.after t).2

theorem Ready.inputs (h : Ready x j d) (a b : Bool) :
    let y := put (put x (j+1) a) (j+2) b
    Ready y j d ∧ step y (j+1)=nor a b ∧
    Ready (run y (duration d)) (j+↑d) d ∧ run y (duration d) (j+↑d+1)=nor a b := by
  have g := (h.replace (i:=j+1) (by omega) a).replace (i:=j+2) (by omega) b
  have e : value (put (put x (j+1) a) (j+2) b) j=nor a b := by
    simp [value,put]
  exact ⟨g,g.issue.2.trans e,g.next.1,g.next.2.trans e⟩

theorem Ready.often (h : Ready x j d) (k : Nat) :
    ∃ i, k≤i ∧ i≤k+1 ∧ old x j d i=false := by
  cases e : old x j d k
  · exact ⟨k,by omega,by omega,e⟩
  refine ⟨k+1,by omega,by omega,?_⟩
  rw [(h.gate k).2,e,nor,Bool.true_or]
  rfl

def Transfer (x : Row) (j : Int) : Prop :=
  Ready x j 1 ∧ x (j+1)=false ∧ step x (j+1)=(!x (j+2)) ∧
  run x 173 (j+2)=(!x (j+2)) ∧
  ∀ b : Bool,
    let y := put x (j+2) b
    Ready y j 1 ∧ step y (j+1)=(!b) ∧
    (∀ i<15, run y (17+10*i) (j-13+↑i)=(!b)) ∧
    Ready (run y 173) (j+1) 1 ∧ run y 173 (j+2)=(!b) ∧
    ∀ t : Nat, ∀ k>j+2+↑t, run y t k=run x t k

theorem Ready.transfer (h : Ready x j 1) (e : x (j+1)=false) : Transfer x j := by
  have a : value x j=(!x (j+2)) := by rw [value,nor,e,Bool.false_or]
  refine ⟨h,e,h.issue.2.trans a,?_,?_⟩
  · have u := h.next.2.trans a
    rw [show j+↑(1:Nat)+1=j+2 by omega] at u
    exact u
  intro b
  have g := h.replace (i:=j+2) (by omega) b
  have f : value (put x (j+2) b) j=(!b) := by
    simp [value,nor,put,e]
  refine ⟨g,g.issue.2.trans f,?_,g.next.1,?_,protects _ _ _⟩
  · intro i hi
    rw [show 17+10*i=15+(10*i+2) by omega,show j-13+↑i=j-14+↑i+1 by omega]
    exact (g.travel i hi).trans f
  have u := g.next.2.trans f
  rw [show j+↑(1:Nat)+1=j+2 by omega] at u
  exact u

theorem Ready.recurring (h : Ready x j 1) (k : Nat) :
    ∃ i, k≤i ∧ i≤k+1 ∧ Transfer (run x (i*173)) (j+↑i) := by
  obtain ⟨i,lo,hi,e⟩ := h.often k
  have z := (h.all i).transfer e
  rw [origin,Nat.mul_one] at z
  exact ⟨i,lo,hi,z⟩

theorem unbounded (a : Nat) (bound : Int) :
    ∃ i : Nat, bound<↑i+2 ∧ seed 1 a (↑i+2)=false ∧
      Transfer (run (seed 1 a) (i*173)) i := by
  obtain ⟨i,lo,_,e⟩ := (prepared 1 a).recurring (bound.toNat+a.log2)
  rw [Int.zero_add] at e
  refine ⟨i,by omega,?_,e⟩
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))

end Rule30.Quad.Radial
