import Rule30.MovingReelStored

/-! No sensor values before setup are needed. Even an entirely
different prelude followed by the same storage trace would give
identical answers, including the exclusion of every early report. -/
namespace Rule30.MovingReel

def recognizes (f : Nat → Bool) (t : Nat) := ∀ i : Fin 110256,f (t+i.val)=signature i

variable {a : Bool} {n t : Nat} {f : Nat → Bool}

theorem recognizes.late (g : recognizes f t)
    (h : ∀ u,103081≤u → f u=run (exampleSeed a n) u (-48520)) : 103081≤t := by
  have z := g ⟨110255,by decide⟩
  rw [h _ (by dsimp;omega),signature.last] at z
  have l : t+110255<settled n := by
    apply Decidable.byContradiction
    intro d
    rw [exampleSeed,finiteSeed.after _ _ _ _ _ _ _ (by dsimp;omega)] at z
    contradiction
  have y : watch (station (generated a true true false true (delay n)))
      (t+8*period-103081) := by
    intro i u
    rw [←finiteSeed.trace _ _ _ _ _ _ _ (by unfold settled period at *;omega),station.sensor,
      show 103081+(t+8*period-103081+i)=t+(8*period+i) by unfold period;omega]
    have q := g ⟨8*period+i,by unfold period;omega⟩
    rw [h _ (by dsimp;unfold period;omega)] at q
    have w := bright.last i u
    rw [Nat.add_assoc] at w
    exact q.trans w
  obtain ⟨k,q,v⟩ := ((generated.station a true true false true (delay n)).sounded _).mp y
  obtain ⟨r,_,_⟩ := (snapshot.active _ _ _).mp v
  unfold moment period release at *
  omega

theorem recognizes.same (h : ∀ u,103081≤u → f u=run (exampleSeed a n) u (-48520)) (t : Nat) :
    recognizes f t ↔ t=startMark n ∧ a=false := by
  constructor
  · intro g
    have l := g.late h
    apply (exampleSeed.signal a n t).mp
    intro i
    rw [←h _ (by omega)]
    exact g i
  rintro ⟨rfl,q⟩ i
  rw [h _ (by unfold startMark;omega)]
  exact (exampleSeed.signal a n _).mpr ⟨rfl,q⟩ i

end Rule30.MovingReel
