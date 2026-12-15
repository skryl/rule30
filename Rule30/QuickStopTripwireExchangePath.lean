import Rule30.QuickStopTripwireExchangeRows

/-! The receipt is followed by exactly one or three more
complete laps. A single fixed site then reports first emptiness. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Exchange

def path (w : Data) (b : Bool) (t : Nat) :=
  if t<154 then run machine t else if t<770 then run (base w) (t-154)
  else run (launch w b) (t-770)

variable (w : Data) (b : Bool)

theorem left (i : Nat) (h : i<154) : path w b i=run machine i := by
  rw [path,if_pos h]

theorem middle (i : Nat) (h : i<616) :
    path w b (154+i)=run (base w) i := by
  rw [path,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

theorem right (i : Nat) : path w b (770+i)=run (launch w b) i := by
  rw [path,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem generated (i : Nat) :
    path w (early w) (154+i)=run (base w) i := by
  by_cases v : i<616
  · exact middle _ _ _ v
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
  rw [←Nat.add_assoc,show 154+616=770 by decide,right,direct,run_add]

theorem natural : path key true=run machine := by
  funext i
  by_cases v : i<154
  · exact left _ _ _ v
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
  rw [show true=early key by decide,generated,unchanged,run_add]

theorem times : 770+22*gap b=date b ∧ date b+54=bell b := by
  cases b <;> decide

section
variable {x : Row} {j : Nat}

private theorem waiting (a : Displays x .one) (h : ∀i<j,stop x i=false) : Holds x j := by
  induction j with
  | zero => exact ⟨a,fun i l => by omega⟩
  | succ j ih =>
    have g := ih (fun i l => h i (by omega))
    have p := pass g.1 (h _ (by omega))
    refine ⟨p.2,fun i l => ?_⟩
    rcases (show i<j ∨ i=j by omega) with v|rfl
    · exact g.2 _ v
    exact ⟨g.1,p.1⟩

private theorem before (a : Displays x .one) (h : ∀i<j,stop x i=false) :
    ∀i≤2*j,trial x i=false := by
  intro i l
  have w := waiting a h
  rcases (show i=2*j ∨ i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with v|v|v
  · rw [v];exact w.1.1.wait
  · by_cases e : i=2*j
    · rw [e];exact w.1.1.wait
    rw [v];exact (w.2 (i/2) (by omega)).1.1.wait
  rw [v];exact (w.2 (i/2) (by omega)).2.1.wait

private theorem intact {x : Row} (a : Displays x .one) {j : Nat} (g : ∀i<j,stop x i=false)
    {t : Nat} (l : t<22*j) : run x t 3=idle t :=
  a.1.1.through (k:=2*j) (fun i v => before a g i (by omega)) (by omega)

private theorem done {x : Row} {m : Nat} (a : Displays x .one) (u : ∀i<m,stop x i=false)
    (j : Nat) (l : j<m) : lap (run x) j := by
  obtain ⟨g,h⟩ := (waiting a u).2 j l
  have e := u j l
  simp only [stop,decide_eq_false_iff_not,Decidable.not_not,choice] at e
  rw [lap,show 22*j=11*(2*j) by omega,←Nat.mul_succ]
  exact ⟨g,e,h⟩

end

theorem writing (j : Nat) (l : 22*j<date b) : lap (path w b) j := by
  by_cases p : j<7
  · rw [lap,left _ _ _ (by omega),left _ _ _ (by omega)]
    exact done (x:=machine) (board baseCheck.1).starts.1 startRow.1 _ p
  by_cases q : j<35
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
    rw [lap,show 22*(7+i)=154+22*i by omega,Nat.add_assoc,
      middle _ _ _ (by omega),middle _ _ _ (by omega)]
    exact done (x:=base w) (board (dataCheck w).1).starts.1 (middleRow w).1 _ (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  rw [lap,show 22*(35+i)=770+22*i by omega,Nat.add_assoc,right,right]
  exact done (x:=launch w b) (opens w b) (tail w b).1 _
    (by have := times b;omega)

private theorem finish :
    Displays (path w b (date b)) .one ∧ Pulse.Finish (path w b (date b)) .ten := by
  obtain ⟨_,h,g⟩ := tail w b
  rw [←(times b).1,right,show 22*gap b=11*(2*gap b) by omega]
  change select (pins (row _ _))=.ten at g
  have p : advance .one (pins (row (launch w b) (2*gap b)))=.ten := g
  have d := h.next (by rw [p];decide)
  rw [p] at d
  exact ⟨h,Pulse.straight h.2 h.1.wait g (Or.inr rfl) d⟩

theorem afterDate (i : Nat) :
    path w b (date b+i)=run (path w b (date b)) i := by
  rw [←(times b).1,Nat.add_assoc,right,right,run_add]

theorem finalWrite : ending (path w b) (date b) := by
  obtain ⟨h,_,g,u,v,d,_⟩ := finish w b
  rw [ending,afterDate,afterDate,afterDate]
  exact ⟨h,g,u,(d.resolve_left (by decide)).2,v⟩

theorem trace : Pulse.Clock (path w b) (bell b) := by
  obtain ⟨h,_,_,_,_,_,q⟩ := finish w b
  rw [←(times b).2]
  refine Pulse.clock (k:=4) (a:=date b) (by cases b <;> decide) ?_
    (afterDate w b) h.1.1 q
  intro t l
  by_cases d : t<154
  · rw [left _ _ _ d]
    exact intact (x:=machine) (board baseCheck.1).starts.1 startRow.1 d
  by_cases k : t<770
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
    rw [middle _ _ _ (by omega),
      show idle (154+i)=idle i by unfold idle;rw [show (154+i)%11=i%11 by omega]]
    exact intact (x:=base w) (board (dataCheck w).1).starts.1 (middleRow w).1 (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [right,show idle (770+i)=idle i by unfold idle;rw [show (770+i)%11=i%11 by omega]]
  exact intact (opens w b) (tail w b).1 (by have := times b;omega)

end Rule30.Quick.Stop.Free.Tripwire.Exchange
