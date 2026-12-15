import Rule30.CompassQueueFlarePort

/-! Every armed contact includes all lower copies one spatial
period apart. A first low at an upper copy produces a first low
at the next after 26 complete waits. There is no separately
prepared cable between them. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)

def link (n m : Nat) := n+11*m

variable {x : Row} {n m j : Nat}

theorem Armed.lower (a : Armed x (site (link n (m+1)))) :
    Armed x (site n) := by
  have u (i : Int) (b : i<site n+4) : x i=bit (47+(i-site n)) := by
    rw [a.1 _ (by unfold site link at *;omega)]
    exact same (by unfold site link;omega)
  constructor
  · exact fun i hi => u i (by omega)
  rw [word,u _ (by omega),word,u _ (by omega),word,u _ (by omega),word,u _ (by omega),word,
    show 47+(site n-site n)=(47:Int) by omega,
    show 47+(site n+1-site n)=(48:Int) by omega,
    show 47+(site n+1+1-site n)=(49:Int) by omega,
    show 47+(site n+1+1+1-site n)=(50:Int) by omega]
  decide

theorem Armed.chain (h : Armed x (site (link n m))) : Armed x (site n) := by
  cases m with
  | zero => exact h
  | succ m => exact Armed.lower (m:=m) h

theorem Armed.forward (h : Armed x (site (link n m))) (b : firstLow x (site (link n m)) j) :
    firstLow x (site n) (j+26*m) := by
  have z := (h.time _).mpr ⟨j,b,rfl⟩
  obtain ⟨k,f,e⟩ := (h.chain.time _).mp z
  rw [show j+26*m=k by unfold flightTime link at e;omega]
  exact f

theorem Armed.trace (h : Armed x (site (link n m))) :
    firstLow x (site n) j ↔
      ∃ k,firstLow x (site (link n m)) k ∧ j=k+26*m := by
  constructor
  · intro b
    have z := (h.chain.time _).mpr ⟨j,b,rfl⟩
    obtain ⟨k,f,e⟩ := (h.time _).mp z
    exact ⟨k,f,by unfold flightTime link at e;omega⟩
  rintro ⟨k,b,rfl⟩
  exact h.forward b

theorem Armed.silence (h : Armed x (site (link n m))) :
    (∃ k,low x (site n) k) ↔ ∃ k,low x (site (link n m)) k := by
  rw [←h.chain.heard,←h.heard]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
