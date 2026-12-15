import Rule30.WatchHeadCanalFrontierBand

/-! The universal first-contact bound at every clock phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier

variable {x : Row} {b : Int} {j : Fin 13}

theorem passage (h : Lower x b (j.val+1)) :
    trace x (b-41) (j.val+2) (139-j.val) ∧
    Lower (run x (139-j.val)) (b-41) 11 := by
  have l := drop (i:=j.val) (by rw [length];omega) complete
  rw [Nat.add_comm] at l
  have a : Holds (entry j.val) x (b-41) := by
    refine ⟨block j.val,(covers j).2,?_⟩
    rw [(covers j).1]
    intro i hi
    rw [show b-41+1+↑i=b-↑(40-i:Nat) by omega,h]
    exact bits j ⟨i,hi⟩
  have e := startHere h.west l a
  rw [List.length_drop,length,show 140-j.val-1=139-j.val by omega] at e
  exact ⟨e,e.2.phase (by omega)⟩

def interval (j : Fin 13) (n : Nat) := 139-j.val+129*n

theorem guarded (h : Lower x b (j.val+1)) (n : Nat) :
    ∀ u<interval j n, ¬hit (run x u) (b-41*↑(n+1:Nat)) := by
  obtain ⟨a,c⟩ := passage (j:=j) h
  rw [show b-41*↑(n+1:Nat)=b-41-41*↑n by omega]
  intro i l
  by_cases g : i<139-j.val
  · exact a.dark n _ g
  rw [show i=139-j.val+(i-(139-j.val)) by omega,run_add]
  exact (shield c n).1 _ (by unfold interval at l;omega)

theorem standard (h : Lower x b 0) (n : Nat) :
    ∀ u<127+129*n, ¬hit (run x u) (b-41*↑(n+1:Nat)) :=
  guarded (j:=⟨12,by decide⟩) (h.phase (by decide)) n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
