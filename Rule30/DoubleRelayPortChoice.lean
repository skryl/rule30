import Rule30.DoubleRelayPortLaunch

/-!
Two unedited orbits run on identical command tapes and differ
initially at one site. In rotation zero that site changes each
arrival time of 11. In rotation one it selects exhaustion.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay

theorem relay (a : Phase) (b : Bool) :
    run (launch a b) 663 (-301)=b ∧ run (launch a b) 6566 7=b ∧
    Pent.read (run (launch a b) 6566)=pending b ∧
    Pent.read (run (launch a b) 13132)=action a (pending b) := by
  obtain ⟨v,e,p,_,_,_,q⟩ := (loaded a b).consumed
  have h : control a 0=a := Fin.ext (by unfold control phase;dsimp;omega)
  rw [←run_add] at e p q
  rw [h] at q
  exact ⟨v,e,p,q⟩

theorem common (a : Phase) (n : Nat) (j : Int) (lo : j< -2) :
    run (launch a false) (6566*(n+1)) j=run (launch a true) (6566*(n+1)) j := by
  have e := (loaded a false).sameTape (loaded a true) n j lo
  rwa [←run_add,←run_add,show 663+(6566*n+5903)=6566*(n+1) by omega] at e

def first (b : Bool) := if b then 27382 else 7684

theorem launchDelay (b : Bool) (t : Nat) :
    doubleWord.fires (run (launch 0 b) t) ↔ ∃ n, t=39396*n+first b := by
  by_cases v : t<663
  · refine iff_of_false (startup _ _ _ v) ?_
    rintro ⟨n,e⟩
    cases b <;> simp [first] at e <;> omega
  rw [show t=663+(t-663) by omega,run_add,(loaded 0 b).rawDelay (by decide)]
  have g : first b=663+wait b := by cases b <;> decide
  rw [g]
  exact ⟨fun ⟨n,e⟩ => ⟨n,by omega⟩,fun ⟨n,e⟩ => ⟨n,by omega⟩⟩

theorem launchContinues (b : Bool) (t : Nat) :
    ¬emptyAlarm.fires (run (launch 0 b) t) := by
  by_cases v : t<663
  · exact startup _ _ _ v
  rw [show t=663+(t-663) by omega,run_add]
  exact (loaded 0 b).continues (by decide) _

theorem launchExhaustion (b : Bool) (t : Nat) :
    emptyAlarm.fires (run (launch 1 b) t) ↔ b=true ∧ ∃ n, t=6566*n+14250 := by
  by_cases v : t<663
  · exact iff_of_false (startup _ _ _ v) (by rintro ⟨_,n,e⟩;omega)
  rw [show t=663+(t-663) by omega,run_add]
  cases b
  · rw [emptyAlarm,(loaded _ _).events]
    refine iff_of_false ?_ (by simp)
    rintro ⟨n,_,v⟩
    rw [show pending false=loop 4 from rfl,offset _ _ _ _ (by decide)] at v
    exact nonzero _ v
  rw [(loaded _ _).exhausts (by decide),and_iff_right rfl]
  exact ⟨fun ⟨n,e⟩ => ⟨n,by omega⟩,fun ⟨n,e⟩ => ⟨n,by omega⟩⟩

theorem launchStops (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial (source 1) (word (pending b))) ↔ b=true := by
  rw [launchCorrect,launchRow]
  constructor
  · rintro ⟨t,h⟩
    exact ((launchExhaustion b t).mp h).1
  intro e
  exact ⟨14250,(launchExhaustion b 14250).mpr ⟨e,0,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
