import Rule30.BlankCodeIrregular

/-!
Running disjoint copies forward needs enough space for both
edges of a copy to grow. Two low sites between successive
occupied intervals suffice, even on an unbounded row.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

theorem Copies.locate (q : Copies m x b S) (v : Last m (fromEdge x b) d)
    (h : x (b+r)=true) : ∃j, S j ∧ j≤r ∧ r≤j+d := by
  obtain ⟨j,s,l,a⟩ := q.cover r h
  refine ⟨j,s,l,?_⟩
  by_cases e : j+d<r
  · have t := q.matchAt j s (r-j) (by omega) (by omega)
    have u := v.off (r-j) (by omega) (by omega)
    rw [fromEdge] at u
    rw [show b+j+(r-j)=b+r by omega,h,u,Bool.and_false] at t
    contradiction
  omega

theorem Copies.leading (q : Copies m x b S) (v : Last m (fromEdge x b) d)
    (room : d+2<↑m) (a : S i) (lo : -2≤r) (hi : r<0) :
    x (b+i+r)=false := by
  cases h : x (b+i+r)
  · rfl
  rw [Int.add_assoc] at h
  obtain ⟨j,s,l,z⟩ := q.locate v h
  have := q.separate _ _ s a (by omega)
  omega

theorem Copies.halo (q : Copies m x b S) (v : Last m (fromEdge x b) d)
    (room : d+2<↑m) (a : S i) (lo : -2≤r) (hi : r<↑m) :
    x (b+i+r)=x (b+r) := by
  by_cases h : r<0
  · have e := q.leading v room q.first lo h
    rw [Int.add_zero] at e
    rw [q.leading v room a lo h,e]
  rw [q.matchAt _ a _ (by omega) hi,Bool.true_and]

theorem Copies.push (q : Copies m x b S) (v : Last m (fromEdge x b) d)
    (room : d+2<↑m) :
    Copies m (step x) (b-1) S ∧ Last m (fromEdge (step x) (b-1)) (d+2) := by
  have z : PairOff x (b-1+↑m) := by
    constructor
    · rw [show b-1+↑m-1=b+(↑m-2) by omega]
      exact v.off _ (by omega) (by omega)
    rw [show b-1+↑m=b+(↑m-1) by omega]
    exact v.off _ (by omega) (by omega)
  refine ⟨⟨q.first,q.separate,?_,?_⟩,advance (by rw [Int.sub_add_cancel];exact v) z⟩
  · intro j a k lo hi
    rw [Bool.true_and,step,step]
    have e (u : Int) := q.halo v room (r:=u) a
    rw [show b-1+j+k-1=b+j+(k-2) by omega,show b-1+j+k=b+j+(k-1) by omega,
      show b+j+(k-1)+1=b+j+k by omega,e (k-2) (by omega) (by omega),e (k-1) (by omega) (by omega),
      e k (by omega) (by omega),show b-1+k-1=b+(k-2) by omega,show b-1+k=b+(k-1) by omega,
      show b+(k-1)+1=b+k by omega]
  intro r h
  have witness : ∃l, r-2≤l ∧ l≤r ∧ x (b+l)=true := by
    rw [step,localRule,show b-1+r-1=b+(r-2) by omega,show b-1+r=b+(r-1) by omega,
      show b+(r-1)+1=b+r by omega] at h
    cases e : x (b+r)
    · cases f : x (b+(r-1))
      · rw [e,f] at h
        exact ⟨r-2,by omega,by omega,by simpa using h⟩
      exact ⟨r-1,by omega,by omega,f⟩
    exact ⟨r,by omega,by omega,e⟩
  obtain ⟨l,u,a,on⟩ := witness
  obtain ⟨j,s,lo,hi⟩ := q.locate v on
  exact ⟨j,s,by omega,by omega⟩

end Rule30.BlankCode
