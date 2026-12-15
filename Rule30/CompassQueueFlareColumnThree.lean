import Rule30.CompassQueueFlareColumnPrograms

/-! The first 00 is accompanied by three consecutive zeros
at sites one through three. On the Panel placement both possible
one-tick tests at site two have already matched by tick one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
open Center (word_bit)
open Center.Reverse (word short)

variable {x : Row} {n t : Nat}

def triple (y : Row) := y 1=false ∧ y 2=false ∧ y 3=false

theorem impliesPair (h : triple (run x t)) : pair x t := by
  refine ⟨h.2.1,?_⟩
  change Rule30.step (run x t) 2 = false
  rw [Rule30.step,show (2:Int)-1=1 by decide,show (2:Int)+1=3 by decide,h.1,h.2.1,h.2.2]
  rfl

theorem low (w : Wave x (site n) t) (l : t+2=flightTime n) : triple x := by
  unfold Wave at w
  unfold flightTime at l
  rw [show center (site n) t=1 by unfold center site;omega,
    show t%26=16 by omega] at w
  have table : ∀ i : Fin 32,(flight 16).testBit i.val=true →
      i.val.testBit 0=false ∧ i.val.testBit 1=false ∧ i.val.testBit 2=false := by
    decide +kernel
  have u := table ⟨word x 1 5,short ..⟩ w.2
  simp only [word_bit _ _ (show 0<5 by decide),word_bit _ _ (show 1<5 by decide),
    word_bit _ _ (show 2<5 by decide)] at u
  exact u

theorem zeros (h : Armed x (site n)) (u : initialPair x t) : triple (run x t) := by
  obtain ⟨k,p,e⟩ := (h.exact _).mp ((time h).mp u)
  have l : 11*k ≤ t := by unfold flightTime at e;omega
  have z := low ((h.start p).run (t-11*k)) (by omega)
  rwa [←run_add,show 11*k+(t-11*k)=t by omega] at z

theorem three (h : Armed x (site n)) : initialPair x t ↔
    triple (run x t) ∧ ∀ i<t, ¬triple (run x i) := by
  constructor
  · intro e
    exact ⟨zeros h e,fun i l z => e.2 i l (impliesPair z)⟩
  rintro ⟨e,f⟩
  have b := (equivalence h).mp ⟨_,impliesPair e⟩
  obtain ⟨i,p⟩ := earliest (h.detector.mp b)
  let j := 11*i+flightTime n-2
  have u := h.report p
  rw [show 11*i+flightTime n=j+2 by unfold j flightTime;omega] at u
  have v := complete h u
  rcases Nat.lt_trichotomy t j with l|l|l
  · exact False.elim (v.2 _ l (impliesPair e))
  · rwa [l]
  exact False.elim (f _ l (zeros h v))

theorem minimal (h : Armed x (site 0)) : x 2=false ∧ run x 1 2=true := by
  have a := h.1 2 (by decide)
  have b := (h.prefix 1 (by decide)).1 2 (by decide)
  rw [a,b];decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
