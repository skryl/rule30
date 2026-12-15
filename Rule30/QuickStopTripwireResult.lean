import Rule30.QuickStopTripwireBeat
import Rule30.QuickStopTripwireHistory

/-! Every normal write and the eventual terminating write.
The ordinary run has both true settings. The two diagnostic
delays distinguish phases of a finite computation only. -/
namespace Rule30.Quick.Stop.Free.Tripwire

def lap (y : Nat → Row) (j : Nat) :=
  Displays (y (22*j)) .one ∧ select (pins (y (22*j)))=.eleven ∧
  Displays (y (22*j+11)) .eleven

private theorem done {x : Row} {m : Nat} (a : Board x) (u : ∀i<m,stop x i=false)
    (j : Nat) (l : j<m) : lap (run x) j := by
  obtain ⟨g,h⟩ := (a.waiting u).2 j l
  have e := u j l
  simp only [stop,decide_eq_false_iff_not,Decidable.not_not,choice] at e
  rw [lap,show 22*j=11*(2*j) by omega,←Nat.mul_succ]
  exact ⟨g,e,h⟩

variable (w : Data) (b : Bool)

theorem writing (j : Nat) (l : 22*j<rewrite b) : lap (history w b) j := by
  by_cases p : j<7
  · rw [lap,left _ _ _ (by omega),left _ _ _ (by omega)]
    exact done (x:=entry) (board deliveredCheck.1) startRow.1 _ p
  by_cases q : j<32
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
    rw [lap,show 22*(7+i)=154+22*i by omega,Nat.add_assoc,
      middle _ _ _ (by omega),middle _ _ _ (by omega)]
    exact done (x:=firstCopy w) (board (switchCheck w).1) (middleRow w).1 _ (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  rw [lap,show 22*(32+i)=704+22*i by omega,Nat.add_assoc,right,right]
  exact done (x:=lastCopy w b) (board (forceCheck w b).1) (lastRow w b).1.2 _
    (by have := times b;omega)

def ending (y : Nat → Row) (t : Nat) :=
  Displays (y t) .one ∧ select (pins (y t))=.ten ∧
  Displays (y (t+11)) .ten ∧ Displays (y (t+22)) .zero ∧ Displays (y (t+33)) .vacant

theorem finalWrite : ending (history w b) (rewrite b) := by
  have a : Board (lastCopy w b) := board (forceCheck w b).1
  obtain ⟨h,q,_⟩ := lastRow w b
  obtain ⟨g,d,e,_⟩ := long a h.2 q
  rw [ending,←(times b).1,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,right,right,right,right,
    show 22*laps b+11=11*(2*laps b+1) by omega,
    show 22*laps b+22=11*(2*laps b+2) by omega,
    show 22*laps b+33=11*(2*laps b+3) by omega,
    show 22*laps b=11*(2*laps b) by omega]
  exact ⟨(a.waiting h.2).1,q,g,d,e⟩

theorem selected :
    run (firstCopy w) 550 63=decide (w=key) ∧
    (∀t,event (history w (decide (w=key))) t ↔ t=if w=key then 978 else 1066) ∧
    (∀t,event (history w b) t ↔ t=if b then 978 else 1066) := by
  refine ⟨control w,fun t => ?_,unique w b⟩
  simp only [unique,signal,decide_eq_true_eq]

theorem result :
    (run entry 154 224,run entry 154 220,run entry 154 219)=key ∧
    run entry 704 63=true ∧ (∀j<42,lap (run entry) j) ∧ ending (run entry) 924 ∧
    (∀i<978,run entry i 3=idle i) ∧ run entry 978 3=true ∧ idle 978=false ∧
    (∀t,reports entry t ↔ t=978) := by
  have q := control key
  rw [unchanged,←run_add] at q
  refine ⟨data,q,?_,?_,?_⟩
  · intro j l
    rw [←natural]
    exact writing _ _ _ (by rw [rewrite,if_pos rfl];omega)
  · rw [←natural]
    exact finalWrite key true
  have t := trace key true
  rw [natural] at t
  refine ⟨t.1,t.2.1,t.2.2,fun i => ?_⟩
  have p := unique key true i
  rw [natural] at p
  exact p

end Rule30.Quick.Stop.Free.Tripwire
