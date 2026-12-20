import Rule30.BlankCodeResize

/-!
With a finite seed, all late repetitions can be read from one
earlier row. In particular they cannot disappear and then return.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

theorem Separated.future (e : Edge x b) (p : Separated x b (2*t)) (l : 0<t) :
    Repeated (run x t) (b-↑t) := by
  obtain ⟨S,r,m,a,q,g⟩ := p
  have used : Used m (fromEdge x b) :=
    ⟨0,by omega,by omega,by rw [fromEdge,Int.add_zero];exact e.1⟩
  obtain ⟨d,v⟩ := used.last
  have h := v.hi
  obtain ⟨p,u⟩ := q.resize v g (by omega)
  exact ⟨S,r,m+2*t,by omega,(p.grow u (by omega)).1⟩

/-- From age 17 onward, the entire schedule of disjoint
repetitions can be read from the blank gaps at age seven. -/
theorem Repeated.schedule (e : Edge x b) (z : Steady x) (age : 17≤t) :
    Repeated (run x t) (b-↑t) ↔ Separated (run x 7) (b-7) (2*(t-7)) := by
  constructor
  · rintro ⟨S,r,m,g,q⟩
    have wide := q.narrow e age g
    have a : Copies m (run x (7+(t-7))) (b-↑(7+(t-7))) S := by
      rwa [Nat.add_sub_of_le (show 7≤t by omega)]
    obtain ⟨p,d,v,h⟩ := (Copies.at_seven e z wide).mp a
    have lo := v.lo
    have sep : Apart m S := p.separate
    obtain ⟨u,_⟩ := p.resize v (sep.weaken (m:=d.toNat+1) (by omega)) (by omega)
    exact ⟨S,r,_,by omega,u,sep.weaken (by omega)⟩
  intro a
  have r := a.future (e.after 7) (by omega)
  rwa [←run_add,Nat.add_sub_of_le (show 7≤t by omega),
    show b-↑(7:Nat)-↑(t-7:Nat)=b-↑t by omega] at r

theorem Repeated.before (e : Edge x b) (z : Steady x) (age : 17≤t) (l : 8≤u) (h : u≤t)
    (r : Repeated (run x t) (b-↑t)) : Repeated (run x u) (b-↑u) := by
  have a := (schedule e z age).mp r
  have g := (a.weaken (gap':=2*(u-7)) (by omega)).future (e.after 7) (by omega)
  rwa [←run_add,Nat.add_sub_of_le (show 7≤u by omega),
    show b-↑(7:Nat)-↑(u-7:Nat)=b-↑u by omega] at g

theorem Repeated.deadline (f : Whole x b c) (age : 17≤t)
    (r : Repeated (run x t) (b-↑t)) : 2*(t:Int)≤c-b+27 := by
  obtain ⟨S,⟨i,l,a⟩,m,g,q⟩ := r
  by_cases old : c-b+27<2*(t:Int)
  · have h := (Copies.exact f age old g).mp ⟨S,q⟩
    have := (q.single (f.after _) h i).mp a
    omega
  omega

end Rule30.BlankCode
