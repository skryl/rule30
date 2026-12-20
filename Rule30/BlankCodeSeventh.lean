import Rule30.BlankCodeIsolation

/-!
Characterize every admissible later row by one fixed snapshot.
The test uses the last occupied offset in the first copy at
age seven. Each intervening tick consumes exactly two sites.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

theorem Copies.grow (q : Copies m x b S) (v : Last m (fromEdge x b) d)
    (room : d+2*(t:Int)<↑m) :
    Copies m (run x t) (b-↑t) S ∧
    Last m (fromEdge (run x t) (b-↑t)) (d+2*(t:Int)) := by
  induction t with
  | zero => simpa [run] using And.intro q v
  | succ t ih =>
    obtain ⟨a,g⟩ := ih (by omega)
    rw [run,show b-↑(t+1)=b-↑t-1 by omega,show d+2*↑(t+1)=d+2*↑t+2 by omega]
    exact a.push g (by omega)

theorem Copies.earlier (e : Edge x b) (z : Steady x) (wide : 8≤m)
    (q : Copies m (run x (7+t)) (b-↑(7+t)) S) :
    Copies m (run x 7) (b-7) S ∧
    ∃ d, Last m (fromEdge (run x 7) (b-7)) d ∧
         Last m (fromEdge (run x (7+t)) (b-↑(7+t))) (d+2*(t:Int)) := by
  induction t with
  | zero =>
    have hit : Used m (fromEdge (run x 7) (b-7)) := by
      refine ⟨0,by omega,by omega,?_⟩
      rw [fromEdge,Int.add_zero]
      exact (e.after 7).1
    obtain ⟨d,v⟩ := hit.last
    exact ⟨q,d,v,by simpa using v⟩
  | succ t ih =>
    have a := old_edge (t:=7+t+1) e (by omega)
    rw [←Nat.add_assoc,run] at q
    rw [run] at a
    obtain ⟨past,g⟩ := q.pull wide a (z (7+t))
    rw [show b-↑(7+t+1)+1=b-↑(7+t) by omega] at past
    obtain ⟨c,d,v,r⟩ := ih past
    rw [show b-↑(7+t)=b-↑(7+t+1)+1 by omega] at r
    refine ⟨c,d,v,?_⟩
    rw [←Nat.add_assoc,run,show d+2*↑(t+1)=d+2*↑t+2 by omega]
    exact advance r g

/-- The same starts and padded width occur exactly when each
copy at tick seven has at least 2t trailing zeros to spare. -/
theorem Copies.at_seven (e : Edge x b) (z : Steady x) (wide : 8≤m) :
    Copies m (run x (7+t)) (b-↑(7+t)) S ↔
      Copies m (run x 7) (b-7) S ∧
      ∃ d, Last m (fromEdge (run x 7) (b-7)) d ∧ d+2*(t:Int)<↑m := by
  constructor
  · intro a
    obtain ⟨q,d,v,on⟩ := a.earlier e z wide
    exact ⟨q,d,v,on.hi⟩
  rintro ⟨q,d,v,room⟩
  have h := (q.grow v room).1
  rwa [←run_add,show b-7-↑t=b-↑(7+t) by omega] at h

end Rule30.BlankCode
