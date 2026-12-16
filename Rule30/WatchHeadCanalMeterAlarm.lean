import Rule30.WatchHeadCanalMeterWrite

/-! A low second bit suffices on its own. The first occurrence
of 00 at site −26 then ends 28 ticks after the first empty command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter

def Remainder (y : Nat → Row) (j : Nat) :=
  Pair (y (26*j+19)) false ∧ Single (y (26*j+26)) false ∧
    tape (y (26*j+45))=[] ∧ Break y (26*j+73)

variable {x : Row} {y : Nat → Row} {t j : Nat}

theorem Stored.signal (a : Stored x false) :
    (∀i<54,run x i (-26)=beat (19+i)) ∧ run x 54 (-26)=false := by
  refine ⟨fun i h => ?_,(a.begin.flow (by decide) (t:=54) (by decide)).clock
    (by decide) (by decide) |>.trans (by decide)⟩
  have q := (a.begin.flow (by decide) (t:=i) (by change _≤54;omega)).clock
    (by decide) (by change _≤54;omega)
  rw [if_neg (fun g => (Nat.ne_of_lt h) g.2)] at q
  exact q

theorem Low.bit (a : Low x) : operand x=false := (a.2 4 (by decide)).symm.trans (by decide)

theorem Low.intact (a : Low x) (h : t<19) : run x t (-26)=beat t := by
  have q := (a.begin.flow (by decide) (t:=t) (by change _≤19;omega)).clock
    (by decide) (by change _≤19;omega)
  rw [if_neg (fun g => (by decide : writeTag false≠2) g.1)] at q
  simpa only [show onset (writeTag false)=0 by decide,Nat.zero_add] using q

theorem finishBreak (g : ∀i<26*j+19,y i (-26)=beat i)
    (u : ∀i<54,y (26*j+19+i) (-26)=beat (19+i))
    (v : y (26*j+19+54) (-26)=false) : Break y (26*j+73) := by
  have z (i : Nat) (l : i<26*j+73) : y i (-26)=beat i := by
    by_cases f : i<26*j+19
    · exact g i f
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt f)
    rw [Nat.add_assoc,period,←Nat.add_assoc]
    exact u k (by omega)
  have q : y (26*j+73) (-26)=false := by
    rw [show 26*j+73=26*j+19+54 by omega]
    exact v
  refine ⟨z,q,by rw [period];decide,⟨by omega,?_,q⟩,?_⟩
  · rw [z _ (by omega),show 26*j+73-1=26*j+72 by omega,period];decide
  exact fun i l => dormant (fun k e => z _ (by omega))

theorem reread (g : ∀i<26*j+19,y i (-26)=beat i)
    (s : Stored (y (26*j+19)) false)
    (p : ∀i,y (26*j+19+i)=run (y (26*j+19)) i) : Remainder y j := by
  have u := s.signal
  refine ⟨s.pair,?_,?_,finishBreak g ?_ ?_⟩
  · rw [show 26*j+26=26*j+19+7 by omega,p];exact s.read
  · rw [show 26*j+45=26*j+19+26 by omega,p];exact s.empty
  · intro i l
    rw [p]
    exact u.1 i l
  rw [p]
  exact u.2

theorem release (g : Waiting y j) (s : Low (y (26*j)))
    (p : ∀i,y (26*j+i)=run (y (26*j)) i) : Released y j := by
  have q : Stored (y (26*j+19)) false := by rw [p];exact s.write
  have b (i : Nat) (l : i<26*j+19) : y i (-26)=beat i := by
    by_cases v : i<26*j
    · exact g.2 _ v
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
    rw [p,period]
    exact s.intact (by omega)
  obtain ⟨m,n,r,u⟩ := reread b q (fun i => by rw [Nat.add_assoc,p,p,run_add])
  exact ⟨g,⟨single s.1,s.bit,m,n,r⟩,u⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
