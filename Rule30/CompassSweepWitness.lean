import Rule30.CompassSweepComparison

/-!
The fresh write and its later read both take arbitrarily many
promotions on each installed orbit. Both addresses recur. The
earlier single-bit comparison and the ordinary two-input comparison
apply at these same witnesses.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (state)
open Ruler (frame)

theorem reuse (n limit : Nat) :
    ∃ r k m, limit<r ∧ limit<k ∧
      let a := label n r
      let b := label (step a) m
      crest a k ∧ wait (step a) k m ∧
      limit<depth a ∧ limit<depth b ∧ target b=k := by
  obtain ⟨r,k,f,g,h,v,u,d⟩ := unbounded n limit
  let a := label n r
  have x : crest a k := ⟨h,v⟩
  obtain ⟨m,w,_⟩ := uses x
  have p := nondecreasing a
  have q := monotone (step a) m
  have z := near (n:=label (step a) m) (by rw [w.2.2];exact (w.1 m (Nat.le_refl _)).1)
  change 2*limit+4<mass a at d
  exact ⟨r,k,m,f,g,x,w,u,by change limit<depth (label (step a) m);omega,w.2.2⟩

namespace Panel
variable (q : Panel)

theorem recurrent (n j limit : Nat) :
    ∃ r, limit<q.elapsed n r ∧ target (label n r)=j ∧
      let x := frame (q.row n) (q.elapsed n r)
      q.trace x (q.time (label n r))=some (path (label n r)) ∧
      (q.result (q.atStage (label n r) j) j ^^ q.bias j)=(state (label n (r+1))).record j := by
  obtain ⟨r,f,e⟩ := repeated n j limit
  refine ⟨r,Nat.lt_of_lt_of_le f (q.reaches n r).1,e,?_⟩
  dsimp only
  rw [(q.reaches n r).2.2,q.exactTrace,if_pos rfl,succ,←e]
  exact ⟨rfl,(q.written _).2.2.2.1⟩

theorem feedback (n limit : Nat) :
    ∃ r k m, limit<q.elapsed n r ∧ limit<k ∧
      let a := label n r
      let b := label (step a) m
      let t := q.elapsed (step a) (m+1)
      crest a k ∧ wait (step a) k m ∧
      limit<depth a ∧ limit<depth b ∧ target b=k ∧
      (∀ i≤m, ∀ d, q.returns (q.edited a) i d ↔ q.returns (q.row (step a)) i d) ∧
      q.returns (q.row (step a)) (m+1) t ∧
      (∀ d≤t+q.last k, ¬q.returns (q.edited a) (m+1) d) ∧
      target (label (step (twin a k)) m)=k+3 := by
  obtain ⟨r,k,m,f,g,h,w,u,v,b⟩ := reuse n limit
  refine ⟨r,k,m,Nat.lt_of_lt_of_le f (q.reaches n r).1,g,h,w,u,v,b,?_,
    (q.exactReturns ..).mpr rfl,fun _ p => q.delayed h w p,?_⟩
  · intro i hi d
    exact (q.same h w hi d).trans (q.exactReturns ..).symm
  rw [(q.together h w (Nat.le_refl _)).1,separates (w.1 _ (Nat.le_refl _)) b]

end Panel
end Rule30.Rotor.Front.Pair.Compass.Sweep
