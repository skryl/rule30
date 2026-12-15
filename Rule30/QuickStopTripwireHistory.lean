import Rule30.QuickStopTripwireContact

/-! Concatenate the independently checked intervals. Every
assignment is confined to the named sites on its one row. -/
namespace Rule30.Quick.Stop.Free.Tripwire

def history (w : Data) (b : Bool) (t : Nat) :=
  if t<154 then run entry t else if t<704 then run (firstCopy w) (t-154)
  else run (lastCopy w b) (t-704)

def event (y : Nat → Row) (t : Nat) :=
  4≤t ∧ y (t-4) 3=true ∧ y (t-3) 3=true ∧ y (t-2) 3=true ∧
    y (t-1) 3=false ∧ y t 3=true

variable (w : Data) (b : Bool)

theorem left (i : Nat) (h : i<154) : history w b i=run entry i := by
  rw [history,if_pos h]

theorem middle (i : Nat) (h : i<550) :
    history w b (154+i)=run (firstCopy w) i := by
  rw [history,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

theorem right (i : Nat) : history w b (704+i)=run (lastCopy w b) i := by
  rw [history,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem generated (i : Nat) :
    history w (decide (w=key)) (154+i)=run (firstCopy w) i := by
  by_cases v : i<550
  · exact middle _ _ _ v
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
  rw [←Nat.add_assoc,show 154+550=704 by decide,right,direct,run_add]

theorem natural : history key true=run entry := by
  funext i
  by_cases v : i<154
  · exact left _ _ _ v
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
  rw [show true=decide (key=key) by decide,generated,unchanged,run_add]

theorem times : 704+22*laps b=rewrite b ∧ rewrite b+54=signal b ∧ 708<signal b := by
  cases b <;> decide

private theorem intact {x : Row} (a : Board x) {j : Nat} (g : ∀i<j,stop x i=false)
    {t : Nat} (l : t<22*j) : run x t 3=idle t :=
  a.armed.through (k:=2*j) (fun i v => a.before g i (by omega)) (by omega)

theorem trace :
    (∀t<signal b,history w b t 3=idle t) ∧
    history w b (signal b) 3=true ∧ idle (signal b)=false := by
  have a : Board (lastCopy w b) := board (forceCheck w b).1
  obtain ⟨h,_,g⟩ := lastRow w b
  obtain ⟨u,v,p,_⟩ := a.signal h
  have e : signal b=704+loss (lastCopy w b) (laps b) := by
    rw [g];have := times b;omega
  have f (j : Nat) : idle (704+j)=idle j := by
    unfold idle;rw [show (704+j)%11=j%11 by omega]
  refine ⟨fun t l => ?_,by rw [e,right];exact v,by rw [e,f];exact p⟩
  by_cases d : t<154
  · rw [left _ _ _ d]
    exact intact (x:=entry) (board deliveredCheck.1) startRow.1 d
  by_cases k : t<704
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
    rw [middle _ _ _ (by omega),
      show idle (154+i)=idle i by unfold idle;rw [show (154+i)%11=i%11 by omega]]
    exact intact (x:=firstCopy w) (board (switchCheck w).1) (middleRow w).1 (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [right,f]
  exact u _ (by omega)

private theorem unbroken {y : Nat → Row} {t : Nat}
    (h : ∀i≤t,y i 3=idle i) : ¬event y t := by
  rintro ⟨l,r,s,two,m,v⟩
  rw [h _ (by omega)] at r s two m v
  have u : ∀i : Fin 11,
      ¬(idle i.val=true ∧ idle (i.val+1)=true ∧ idle (i.val+2)=true ∧
        idle (i.val+3)=false ∧ idle (i.val+4)=true) := by decide +kernel
  have a := u ⟨(t-4)%11,by omega⟩
  simp only [idle,Nat.mod_mod,show ((t-4)%11+1)%11=(t-3)%11 by omega,
    show ((t-4)%11+2)%11=(t-2)%11 by omega,show ((t-4)%11+3)%11=(t-1)%11 by omega,
    show ((t-4)%11+4)%11=t%11 by omega] at a
  exact a ⟨r,s,two,m,v⟩

theorem unique (t : Nat) : event (history w b) t ↔ t=signal b := by
  have v := times b
  by_cases l : t<708
  · exact iff_of_false (unbroken (fun i g => (trace w b).1 i (by omega))) (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 704≤t by omega)
  have a : Board (lastCopy w b) := board (forceCheck w b).1
  obtain ⟨h,_,g⟩ := lastRow w b
  have u := (a.signal h).2.2.2 i
  rw [event,show 704+i-4=704+(i-4) by omega,show 704+i-3=704+(i-3) by omega,
    show 704+i-2=704+(i-2) by omega,show 704+i-1=704+(i-1) by omega,
    right,right,right,right,right,show 704+i=signal b ↔ i=loss (lastCopy w b) (laps b) by omega]
  simpa only [reports,show 4≤704+i by omega,show 4≤i by omega,true_and] using u

end Rule30.Quick.Stop.Free.Tripwire
