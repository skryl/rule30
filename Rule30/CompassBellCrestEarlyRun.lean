import Rule30.CompassBellCrestEarly

/-!
Before the first request the five-bit detector is quiet on every
tick. Its first report precedes the lower four-bit detector by
exactly the physical transport delay of the port.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Early
open Queue.Flare
open Queue.Flare.Port (Ready Waiting Call request firstRequest)

variable {x : Row} {a : Int} {j t n : Nat}

theorem quiet (h : Ready x a) (e : ∀ i≤t/11, ¬request x a i) :
    ¬(sign a).fires (run x t) := by
  have p := Queue.Flare.Port.before (j:=t/11) h (fun i l => e _ (by omega))
  rcases p with p|p
  · have r := absent p (t%11) (by omega)
    rwa [←run_add,show 11*(t/11)+t%11=t by omega] at r
  exact False.elim (e _ (by omega) p.pair)

theorem observed (h : Ready x a) (e : firstRequest x a j) :
    First x a (11*j) := by
  constructor
  · rcases Queue.Flare.Port.before h e.2 with p|p
    · have b := p.matching
      have r := e.1
      rw [r.1,r.2] at b
      contradiction
    exact seen p
  intro t l
  exact quiet h (fun i u => e.2 _ (by omega))

theorem precise (h : Ready x a) (e : First x a t) :
    firstRequest x a (t/11) ∧ t=11*(t/11) := by
  have q (i : Nat) (l : 11*i<t) : ¬request x a i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro p
      exact e.2 _ l (observed h ⟨p,fun j u => ih j u (by omega)⟩).1
  have r : request x a (t/11) := by
    apply Classical.byContradiction
    intro f
    apply quiet h _ e.1
    intro i u
    by_cases z : i=t/11
    · rwa [z]
    exact q i (by omega)
  exact ⟨⟨r,fun i u => q i (by omega)⟩,by
    by_cases y : t=11*(t/11)
    · exact y
    exact False.elim (q _ (by omega) r)⟩

theorem timing (h : Ready x (site n)) (t : Nat) :
    First x (site n) t ↔ first x (t+11+flightTime n) := by
  rw [Queue.Flare.Port.time h]
  constructor
  · intro e
    exact ⟨_,(precise h e).1,by have := (precise h e).2;omega⟩
  rintro ⟨j,r,q⟩
  rw [show t=11*j by omega]
  exact observed h r

theorem gate (h : Ready x (site n)) : (sign (site n)).eventually x ↔ rings x := by
  rw [Queue.Flare.Port.exact h]
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro e
    exact quiet h (fun j _ u => e ⟨j,u⟩) g
  rintro ⟨j,q⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : ∃ i<j, request x (site n) i
    · obtain ⟨i,l,p⟩ := e
      exact ih i l p
    exact ⟨_,(observed h ⟨q,fun i l p => e ⟨i,l,p⟩⟩).1⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Early
