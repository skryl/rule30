import Rule30.RayListenGap

/-!
At every sufficiently deep level all four masked exchanges occur.
The next observation of the same ray begins the next operation.
There is no change to the orbit to request an operation.
-/
namespace Rule30.Listen
open Ruler (frame)
open Arithmetic (Tape)
open Transit.Front (Rays)
open Center (Edge)

def Choice (x : Row) (j : Int) (t n : Nat) (a b : Bool) :=
  Visit x j t n ∧ frame x t (j+1)=a ∧ decide (n%2=1)=b

variable {x : Row} {j l : Int} {p t n m i : Nat} {a b : Bool} {r : Nat → Int}

theorem Visit.unique (v : Visit x j t n) (u : Visit x j t m) : n=m := by
  have r := u.next
  have s := v.next
  unfold Available at r s
  rcases Nat.lt_trichotomy n m with lt|eq|gt
  · have e := u.between n lt
    rw [s] at e
    contradiction
  · exact eq
  · have e := v.between m gt
    rw [r] at e
    contradiction

theorem Choice.atVisit (v : Choice x j t n a b) (h : Clock x j p) :
    ∃ q, start x j p 0 q=t ∧ start x j p 0 (q+1)=t+1+n ∧
      slots x j (start x j p 0 (q+1))=rotate a b (slots x j t) := by
  obtain ⟨q,_,eq⟩ := h.covers 0 (Nat.zero_le _) v.1.low
  have f : start x j p 0 (q+1)=t+1+n := by
    rw [start,eq,(h.visit v.1.low).unique v.1]
  exact ⟨q,eq,f,by rw [f,v.1.transfer,v.2.1,v.2.2]⟩

theorem Choice.later (v : Choice x j t n a b) (h : Clock x j p) (k : Nat) :
    Choice x j (t+2*p*k) n a b := by
  induction k with
  | zero => simpa using v
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    refine ⟨⟨?_,?_,?_⟩,?_,v.2.2⟩
    · exact (h.again _ j (Int.le_refl _)).trans ih.1.low
    · intro z lt
      rw [show t+2*p*k+2*p+1+z=t+2*p*k+1+z+2*p by omega,h.again _ _ (by omega)]
      exact ih.1.between z lt
    · unfold Available
      rw [show t+2*p*k+2*p+1+n=t+2*p*k+1+n+2*p by omega,h.again _ _ (by omega)]
      exact ih.1.next
    · rw [h.again _ _ (by omega),ih.2.1]

theorem masks (h : Rays x 1 r) (e : Edge x l) (far : r (i+1)+16≤l) (a b : Bool) :
    ∃ t n, Choice x (r (i+1)) t n a b := by
  have c := listening h i
  have pair (a b : Bool) : ∃ t n, Visit x (r (i+1)) t n ∧
      frame x t (r (i+1)+1)=a ∧ frame x t (r (i+1)+2)=b := by
    obtain ⟨t,f⟩ := h.full e far a b
    obtain ⟨m,_,seen⟩ := f 0 (fun _ => false)
    obtain ⟨a1,b1,z,_⟩ := seen 0
    exact ⟨_,_,c.visit (z 0 (Nat.zero_le _)),a1,b1⟩
  cases a <;> cases b
  · obtain ⟨t,n,v,u,w⟩ := pair false false
    exact ⟨t,n,v,u,by rw [v.immediate.mpr ⟨u,w⟩];decide⟩
  · obtain ⟨t,n,v,u,w⟩ := pair false true
    exact ⟨t,n,v,u,by rw [v.apart (by simp [u,w])];decide⟩
  · obtain ⟨t,n,v,_,_,he,u,_⟩ := c.long
    exact ⟨t,n,v,u,by simp [he]⟩
  · obtain ⟨t,n,v,u,w⟩ := pair true false
    exact ⟨t,n,v,u,by rw [v.apart (by simp [u,w])];decide⟩

/-- Fix the exchange first. Any arbitrarily long additional word
can be specified on the higher carry levels at these exchanges. -/
theorem together (h : Rays x 1 r) (e : Edge x l) (far : r (i+1)+16≤l) (a b : Bool) :
    ∃ t n, ∀ len (w : Tape), ∃ m, m<2^len ∧ ∀ d,
      let u := t+2^(i+2)*(m+2^len*d)
      Choice x (r (i+1)) u n a b ∧
      ∀ k<len, frame x u (r (i+2+k))=w k := by
  obtain ⟨t,n,v⟩ := masks h e far a b
  refine ⟨t,n,fun len w => ⟨_,(h.finds (i+2) t len w).1,fun d => ⟨?_,?_⟩⟩⟩
  · rw [show 2^(i+2)=2*2^(i+1) by rw [Nat.pow_succ,Nat.mul_comm]]
    exact v.later (listening h i) _
  · intro k lt
    simpa only [Transit.Front.sample,Nat.one_mul] using h.appears (i+2) t len d w k lt

end Rule30.Listen
