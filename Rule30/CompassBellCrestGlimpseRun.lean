import Rule30.CompassBellCrestGlimpseEdge

/-!
The same two sites suffice on every ordinary tick, including
on a permanently waiting branch with an arbitrary higher half.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
open Queue.Flare (site flightTime rings first)
open Queue.Flare.Port (Ready Waiting Call request firstRequest)

variable {x : Row} {a : Int} {j t n : Nat}

theorem guarded (h : Ready x a) (e : ∀ i<t/11,¬request x a i) :
    ¬(edge a).fires (run x t) := by
  have r := shield (Queue.Flare.Port.before h e).armed (t:=t%11) (by omega)
  rwa [←run_add,show 11*(t/11)+t%11=t by omega] at r

theorem send (h : Ready x a) (e : firstRequest x a j) :
    Arrived x a (11*j+15) := by
  have b : Call (run x (11*j)) a := by
    rcases Queue.Flare.Port.before h e.2 with p|p
    · have z := p.matching
      have r := e.1
      rw [r.1,r.2] at z
      contradiction
    exact p
  constructor
  · rw [run_add];exact (travel b).1
  intro u l
  by_cases k : u<11*j
  · exact guarded h (fun i v => e.2 i (by omega))
  rw [show u=11*j+(u-11*j) by omega,run_add]
  exact (travel b).2 _ (by omega)

theorem whenEdge (h : Ready x a) :
    Arrived x a t ↔ ∃ j,firstRequest x a j ∧ t=11*j+15 := by
  constructor
  · intro e
    have q : ∃ k,request x a k := by
      apply Classical.byContradiction
      intro b
      exact guarded (t:=t) h (fun k _ v => b ⟨k,v⟩) e.1
    obtain ⟨j,b⟩ := q
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases u : ∃ k<j,request x a k
      · obtain ⟨k,l,v⟩ := u
        exact ih k l v
      have f : firstRequest x a j := ⟨b,fun i l v => u ⟨i,l,v⟩⟩
      exact ⟨_,f,unique e (send h f)⟩
  rintro ⟨j,g,rfl⟩
  exact send h g

theorem transport (h : Ready x (site n)) (t : Nat) :
    Arrived x (site n) t ↔ first x (t+14+26*n) := by
  rw [whenEdge h,Queue.Flare.Port.time h]
  constructor
  · rintro ⟨j,v,e⟩
    exact ⟨j,v,by unfold flightTime;omega⟩
  rintro ⟨j,v,e⟩
  exact ⟨j,v,by unfold flightTime at e;omega⟩

theorem alarm (h : Ready x (site n)) : (edge (site n)).eventually x ↔ rings x := by
  rw [Queue.Flare.Port.exact h]
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro e
    exact guarded (t:=t) h (fun i _ v => e ⟨i,v⟩) g
  rintro ⟨j,q⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : ∃ i<j, request x (site n) i
    · obtain ⟨i,l,p⟩ := e
      exact ih i l p
    exact ⟨_,(send h ⟨q,fun i l p => e ⟨i,l,p⟩⟩).1⟩

theorem minimum (h : Ready x a) :
    (∀ b : Bool,∃ u<11,run x u (a-2)=b) ∧ (∀ b : Bool,∃ u<11,run x u (a-1)=b) := by
  have l (i : Int) (q : i<a) (t : Nat) (e : t<11) :
      run x t i=Queue.Flare.bit (47+39*↑t+(i-a)) :=
    (h.armed.prefix t (by omega)).1 i q
  constructor
  · intro b
    cases b
    · exact ⟨0,by decide,by rw [l _ (by omega) _ (by decide),
        show 47+39*↑(0:Nat)+(a-2-a)=45 by omega];decide⟩
    exact ⟨1,by decide,by rw [l _ (by omega) _ (by decide),
      show 47+39*↑(1:Nat)+(a-2-a)=84 by omega];decide⟩
  intro b
  cases b
  · exact ⟨0,by decide,by rw [l _ (by omega) _ (by decide),
      show 47+39*↑(0:Nat)+(a-1-a)=46 by omega];decide⟩
  exact ⟨2,by decide,by rw [l _ (by omega) _ (by decide),
    show 47+39*↑(2:Nat)+(a-1-a)=124 by omega];decide⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
