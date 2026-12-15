import Rule30.CompassQueueDegreeVisit

/-!
The same physical tap first closes a search for the old end of the
queue and later participates in a pop test of the newly written zero.
The latter may be inside a further search. We use just its prefix
through this slot.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Degree
open Pulse (Word)
open Station (Same)

inductive Scan : Row → Nat → Word → Nat → Prop
  | stop {x i} : Scan x i [] 0
  | more {x i b v t} : q.Pop x i (some b) (skip i b) →
      Scan (q.after x (skip i b)) (i+3) v t → Scan x i (b::v) (skip i b+t)

theorem prefixRead {x : Row} {i j : Nat} {v : Word}
    (h : Same q (j+2) x (q.deck i (v++output))) (a : limit i v=j) :
    ∃ u, Scan x i v u ∧
      q.Pop (q.after x u) j (some false) (skip j false) ∧
      launch i (v++output)+u+skip j false=2^(j+2)*110 := by
  induction v generalizing x i with
  | nil =>
    rw [limit,List.length_nil,Nat.mul_zero,Nat.add_zero] at a
    subst i
    rw [List.nil_append] at h ⊢
    exact ⟨0,.stop,by rw [q.origin];exact h.pop (Nat.le_refl _) (q.zero j [true,true]),
      by rw [Nat.add_zero,formula,skip,show body output=436 from rfl,Nat.pow_succ,Nat.pow_add,
           if_neg (by decide : ¬false=true)];omega⟩
  | cons b v ih =>
    rw [consLimit] at a
    rw [List.cons_append] at h ⊢
    have c := h.pop (by unfold limit at a;omega) (q.symbol ..)
    have d := h.later (skip i b)
    rw [q.advance] at d
    obtain ⟨u,p,e,g⟩ := ih d a
    exact ⟨_,.more c p,by rw [q.plus];exact e,by rw [←Nat.add_assoc,pop,g]⟩

def generated (x : Row) (r s j z : Nat) :=
  ∃ n t i v a u,
    let d := cost grow i true v
    Copies x r n t ∧ i=3*n ∧ r≤n ∧ v.count true+1=z+r ∧
    Event grow.size (data grow).length (q.after x t) false d ∧
    q.Pop (q.after x t) i (some true) (skip i true) ∧
    q.Search (q.after (q.after x t) (skip i true)) j a ∧
    s+t+skip i true+a=2^(j+2) ∧
    Scan (q.after x (t+d)) (i+3) v u ∧
    q.Pop (q.after x (t+d+u)) j (some false) (skip j false) ∧
    s+t+d+u+skip j false=2^(j+2)*110

theorem repeated (r t : Nat) {w : Word} (a : true∈w) :
    generated (localBoard r t w) r (launch 0 w) (slot w.length r) (w.count true) := by
  obtain ⟨n,m,i,v,p,h,b,e,cnt,popn⟩ := arrived r t a
  obtain ⟨f,g⟩ := Same.command (p:=grow) (j:=i) (b:=true) (w:=v) h (by omega)
  have u := h.later (skip i true)
  rw [q.advance] at u
  obtain ⟨z,d,l⟩ := q.search (i+3) v
  rw [e] at d l
  change Same q _ (q.after (q.after _ m) _) (q.deck (i+3) (v++output)) at g
  rw [←q.plus] at g
  obtain ⟨y,c,o,k⟩ := prefixRead g e
  refine ⟨n,m,i,v,z,y,p,by omega,p.count,popn,f,h.pop (by unfold limit at e;omega) (q.one ..),
    u.found (Nat.le_refl _) d,by rw [b,pop,l],c,by rw [q.plus _ (_+_)];exact o,?_⟩
  rw [b,(crossed ..).2]
  exact k

end Rule30.Rotor.Front.Pair.Compass.Queue.Degree
