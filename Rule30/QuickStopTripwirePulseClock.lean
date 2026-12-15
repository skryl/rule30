import Rule30.QuickStopTripwirePulseEnd

/-! Reading the alarm never needs the launch phase. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Pulse

def Clock (y : Nat → Row) (u : Nat) :=
  (∀i<u,y i 3=idle i) ∧ y u 3=true ∧ idle u=false ∧ ∀i,event y i ↔ i=u

variable {y : Nat → Row} {t a k : Nat}

private theorem quiet (h : ∀i≤t,y i 3=idle i) : ¬event y t := by
  rintro ⟨l,r,s,two,u,v⟩
  rw [h _ (by omega)] at r s two u v
  have p : ∀i : Fin 11,
      ¬(idle i.val=true ∧ idle (i.val+1)=true ∧ idle (i.val+2)=true ∧
        idle (i.val+3)=false ∧ idle (i.val+4)=true) := by decide +kernel
  have g := p ⟨(t-4)%11,by omega⟩
  simp only [idle,Nat.mod_mod,show ((t-4)%11+1)%11=(t-3)%11 by omega,
    show ((t-4)%11+2)%11=(t-2)%11 by omega,show ((t-4)%11+3)%11=(t-1)%11 by omega,
    show ((t-4)%11+4)%11=t%11 by omega] at g
  exact g ⟨r,s,two,u,v⟩

theorem clock (d : a%11=0) (u : ∀t<a,y t 3=idle t)
    (p : ∀t,y (a+t)=run (y a) t) (w : Armed (y a))
    (h : First (trial (y a)) k) : Clock y (a+(11*k+10)) := by
  obtain ⟨q,r,s⟩ := w.loss h
  have e (i : Nat) : idle (a+i)=idle i := by
    unfold idle;rw [show (a+i)%11=i%11 by omega]
  have m (i : Nat) (l : i<a+(11*k+10)) : y i 3=idle i := by
    by_cases v : i<a
    · exact u _ v
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
    rw [p,e]
    exact s _ (by omega)
  refine ⟨m,by rw [p];exact q,by rw [e];exact r,fun t => ?_⟩
  by_cases l : t<a+4
  · exact iff_of_false (quiet (fun i v => m _ (by omega))) (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤t by omega)
  have g := w.word (t:=i) h
  rw [event,show a+i-4=a+(i-4) by omega,show a+i-3=a+(i-3) by omega,
    show a+i-2=a+(i-2) by omega,show a+i-1=a+(i-1) by omega,
    p,p,p,p,p,Nat.add_left_cancel_iff]
  simpa only [reports,show 4≤a+i by omega,show 4≤i by omega,true_and] using g

theorem active {x : Row} (h : At 1 t x) (l : t≤22) :
    x 3=idle t ∧ (t=11 → state (pins x)=.eleven) := by
  obtain ⟨i,e⟩ := h.2
  obtain ⟨p,w,b,s⟩ := intact ⟨t,by omega⟩ i
  rw [←e,←Agree.truncate _ _ 3 w,location _ (by decide)] at b
  exact ⟨b,fun v => (exactPins _ p e).1.trans (s v)⟩

end Rule30.Quick.Stop.Free.Tripwire.Pulse
