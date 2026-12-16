import Rule30.WatchHeadCanalMeterThirteenRead

/-! The first vertical word 00100 at site −11 ends at the first
empty command. The first 00 at −26 follows 41 ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen

variable {y : Nat → Row} {t j : Nat}

theorem period (r j t : Nat) : beat r (13*j+t)=beat r t := by
  unfold beat ground field
  rw [show (11+(13*j+t))%13=(11+t)%13 by omega]

theorem dormant (h : ∀i≤t,y i (-11)=beat 11 i) : ¬alarm y t := by
  rintro ⟨l,a,b,c,d,e⟩
  rw [h _ (by omega)] at a b c d e
  have q : ∀i : Fin 13, ¬(beat 11 i.val=false ∧ beat 11 (i.val+1)=false ∧
      beat 11 (i.val+2)=true ∧ beat 11 (i.val+3)=false ∧ beat 11 (i.val+4)=false) := by
    decide +kernel
  have p := q ⟨(t-4)%13,by omega⟩
  simp only [beat,ground,field,show (11+(t-4)%13)%13=(11+(t-4))%13 by omega,
    show (11+((t-4)%13+1))%13=(11+(t-3))%13 by omega,
    show (11+((t-4)%13+2))%13=(11+(t-2))%13 by omega,
    show (11+((t-4)%13+3))%13=(11+(t-1))%13 by omega,
    show (11+((t-4)%13+4))%13=(11+t)%13 by omega] at p
  exact p ⟨a,b,c,d,e⟩

theorem quiet (h : ∀i≤t,y i (-26)=beat 26 i) : ¬Meter.alarm y t := by
  rintro ⟨l,a,b⟩
  rw [h _ (by omega)] at a b
  have q : ∀i : Fin 13, ¬(beat 26 i.val=false ∧ beat 26 (i.val+1)=false) := by
    decide +kernel
  have p := q ⟨(t-1)%13,by omega⟩
  simp only [beat,ground,field,show (11+(t-1)%13)%13=(11+(t-1))%13 by omega,
    show (11+((t-1)%13+1))%13=(11+t)%13 by omega] at p
  exact p ⟨a,b⟩

theorem notify (s : Struck y 11 (13*j+20)) (v : Struck y 26 (13*j+61)) :
    Notified y j := by
  have a : ∀i<13*j+20,y i (-11)=beat 11 i := s.1
  have b : ∀i<13*j+61,y i (-26)=beat 26 i := v.1
  refine ⟨s,⟨⟨by omega,?_,?_,?_,?_,s.2.1⟩,fun i l =>
    dormant (fun k u => s.1 _ (by omega))⟩,v,⟨by omega,?_,v.2.1⟩,
    fun i l => quiet (fun k u => v.1 _ (by omega))⟩
  · rw [a _ (by omega),show 13*j+20-4=13*j+16 by omega,period];decide
  · rw [a _ (by omega),show 13*j+20-3=13*j+17 by omega,period];decide
  · rw [a _ (by omega),show 13*j+20-2=13*j+18 by omega,period];decide
  · rw [a _ (by omega),show 13*j+20-1=13*j+19 by omega,period];decide
  rw [b _ (by omega),show 13*j+61-1=13*j+60 by omega,period];decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
