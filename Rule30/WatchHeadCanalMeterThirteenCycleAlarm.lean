import Rule30.WatchHeadCanalMeterThirteenCycleLive

/-! Site −3 misses its first low on the empty command.
The vertical word 1001 ends there for the first time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle

def Miss (y : Nat → Row) (t : Nat) :=
  (∀i<t,y i (-3)=beat 3 i) ∧ y t (-3)=true ∧ beat 3 t=false ∧ FirstAt (alarm y) t

variable {x : Row} {y : Nat → Row} {b : Bool} {j t : Nat}

theorem dormant (h : ∀i≤t,y i (-3)=beat 3 i) : ¬alarm y t := by
  rintro ⟨l,a,c,d,e⟩
  rw [h _ (by omega)] at a c d e
  have q : ∀i : Fin 13, ¬(beat 3 i.val=true ∧ beat 3 (i.val+1)=false ∧
      beat 3 (i.val+2)=false ∧ beat 3 (i.val+3)=true) := by decide +kernel
  have p := q ⟨(t-3)%13,by omega⟩
  simp only [beat,ground,field,show (11+(t-3)%13)%13=(11+(t-3))%13 by omega,
    show (11+((t-3)%13+1))%13=(11+(t-2))%13 by omega,
    show (11+((t-3)%13+2))%13=(11+(t-1))%13 by omega,
    show (11+((t-3)%13+3))%13=(11+t)%13 by omega] at p
  exact p ⟨a,c,d,e⟩

theorem Waiting.silent (h : Waiting y) (i : Nat) : ¬alarm y i :=
  dormant (fun t _ => h.low t)

theorem intact (a : Fire x) (l : t<7) : run x t (-3)=beat 3 t := by
  have s : ∀i : Fin 7, let f := sector 2 i.val
      37<f.width ∧ ∀z∈f.free,(f.val z).testBit 37=beat 3 i.val := by decide +kernel
  obtain ⟨_,v,e,r⟩ := a.advance (i:=t) (by omega)
  obtain ⟨m,g⟩ := s ⟨_,l⟩
  exact (r 37 m).symm.trans (g v e)

theorem written (a : Stored x b) :
    x (-2)=b ∧ x (-3)=false ∧ Rule30.step x (-3)=(!b) := by
  have r : x (-2)=b := (a.2 38 (by decide)).symm.trans (by cases b <;> decide)
  have s : x (-3)=false := (a.2 37 (by decide)).symm.trans (by cases b <;> decide)
  have u : x (-4)=true := (a.2 36 (by decide)).symm.trans (by cases b <;> decide)
  refine ⟨r,s,?_⟩
  change localRule (x (-4)) (x (-3)) (x (-2))=_
  rw [r,s,u]
  cases b <;> rfl

theorem finish (q : ∀i<date j+12,y i (-3)=beat 3 i) (a : Stored (y (date j+12)) false)
    (e : y (date j+13)=Rule30.step (y (date j+12))) :
    one (y (date j+12))=[false] ∧ two (y (date j+13))=[] ∧ Miss y (date j+13) := by
  obtain ⟨r,s,u⟩ := written a
  have f : y (date j+13) (-3)=true := by rw [e];exact u
  have h (i : Nat) (l : i<date j+13) : y i (-3)=beat 3 i := by
    by_cases g : i<date j+12
    · exact q _ g
    rw [show i=date j+12 by omega,s,date,Nat.add_assoc,period]
    decide
  refine ⟨by rw [one,r],by rw [two,f];rfl,h,f,by rw [date,Nat.add_assoc,period];decide,
    ⟨by omega,?_,?_,?_,f⟩,fun i l => dormant (fun k v => h k (by omega))⟩
  · rw [h _ (by omega),show date j+13-3=13*j+18 by unfold date;omega,period];decide
  · rw [h _ (by omega),show date j+13-2=13*j+19 by unfold date;omega,period];decide
  rw [h _ (by omega),show date j+13-1=13*j+20 by unfold date;omega,period];decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
