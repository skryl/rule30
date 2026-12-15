import Rule30.DoubleRelay

/-!
Lift the live debits to larger even values of C at the station.
The additional magnitude is independent of the launch date. After
the two instructions the unmasked trajectory supplies a later C-zero
date that uniquely determines the magnitude.
-/
namespace Rule30.Double.Relay.Family

variable (m : Nat)

def bit := decide (m≠0)
def extra : Int := 2*↑(m-1:Nat)
def source (i : Int) := (state (bit m) i).shift 0 (extra m)
def exit := exitState.shift 0 (extra m)

theorem early (n : Nat) :
    source m (-32*n)=⟨0,30*(n:Int),16*(n:Int)+2*(m:Int)⟩ := by
  rw [source,Relay.early]
  cases m <;> simp [State.shift,extra,bit] <;> omega

theorem active (i : Int) : (source m i).b=0 ↔ i=0 ∨ i=1 := by
  simpa [source,State.shift] using Relay.active (bit m) i

theorem debit_eq (i : Int) : debit (source m i)=debit (state (bit m) i) := by
  have b : (source m i).b=(state (bit m) i).b := by simp [source,State.shift]
  rw [debit,debit,b]
  split
  · rename_i h
    rcases (Relay.active _ _).mp h with rfl|rfl <;>
      cases m <;> simp [source,State.shift,initial,middle,bit,extra] <;> omega
  rw [State.p,State.p,b]

theorem step (i : Int) : source m (i+1)=command (source m i) := by
  rw [command,debit_eq,source,source,advance_state,State.shift_next]
  simp only [State.shift,command]
  congr 1
  omega

theorem steps (i : Int) (n : Nat) :
    source m (i+n)=iterateSource command (source m i) n := by
  induction n generalizing i with
  | zero => simp [iterateSource]
  | succ n ih =>
    rw [iterateSource,← step,← ih,show i+↑(n+1:Nat)=i+1+↑n by omega]

theorem compatible (i : Int) : port (source m i)=port (state (bit m) i) := by
  have b : (source m i).b=(state (bit m) i).b := by simp [source,State.shift]
  apply Mask.same_residues.mpr
  rw [upper,upper,b]
  split
  · simp [State.p,State.q,source,State.shift]
  simp [State.p,State.q,source,State.shift,extra,
    show ((state (bit m) i).c+2*↑(m-1:Nat))%2=(state (bit m) i).c%2 by omega]

theorem past (i : Int) (h : i<0) : (source m i).tag=0 := by
  have p := positive (bit m) i h
  rw [State.tag_eq_zero,source]
  simp only [State.shift,extra]
  omega

theorem at_station (i : Int) (h : i=0 ∨ i=1) :
    (source m i).tag=(state (bit m) i).tag := by
  rcases h with rfl|rfl <;> cases m <;>
    simp [source,State.tag,State.shift,initial,middle,bit,extra] <;> omega

theorem after_station (i : Int) (h : 2≤i) :
    source m i=Mask.atTime unmasked (exit m) (i-2) := by
  rw [source,state,if_neg (by omega),if_neg (by omega),exit,Mask.atTime_shift]

/-- Additional command count from date 2 to the final C-zero event. -/
def wait := (Mask.last unmasked (exit m)).toNat

private theorem monotone (q : State) (t : Int) (n : Nat) :
    (Mask.atTime unmasked q (t+↑n)).c≤(Mask.atTime unmasked q t).c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p := Mask.step_bounds unmasked (Mask.atTime unmasked q (t+↑n))
    rw [show t+↑(n+1:Nat)=t+↑n+1 by omega,Mask.atTime_succ]
    omega

theorem duration : (wait m:Int)=Mask.last unmasked (exit m) := by
  apply Int.toNat_of_nonneg
  obtain ⟨j,h⟩ := Mask.exists_c_zero unmasked (exit m)
  by_cases p : 0≤j
  · exact Int.le_trans p (Mask.bounds (m:=unmasked) (s:=exit m) (t:=j)
      (fun e => (State.tag_eq_zero _ |>.mp e).2 h)).2
  have u := monotone (exit m) j (-j).toNat
  rw [show j+↑(-j).toNat=0 by omega,Mask.atTime_zero,h] at u
  apply (Mask.bounds (m:=unmasked) (s:=exit m) (t:=0) _).2
  rw [Mask.atTime_zero,ne_eq,State.tag_eq_zero]
  simp only [exit,State.shift,exitState,extra] at u ⊢
  omega

def endDate : Int := 2+↑(wait m)

theorem final_hit : (source m (endDate m)).tag≠0 := by
  rw [endDate,after_station m _ (by omega),show 2+↑(wait m)-2=(wait m:Int) by omega,
    duration]
  exact Mask.last_active _ _

theorem final_zero : (source m (endDate m)).c=0 := by
  have p := final_hit m
  rw [ne_eq,State.tag_eq_zero] at p
  have := active m (endDate m)
  unfold endDate at *
  omega

theorem quiet (i : Int) (h : endDate m<i) : (source m i).tag=0 := by
  unfold endDate at h
  rw [after_station m i (by omega)]
  by_cases p : (Mask.atTime unmasked (exit m) (i-2)).tag=0
  · exact p
  have := (Mask.bounds p).2
  rw [← duration] at this
  omega

/-- A single C-zero date at or after date 2 recovers the high part. -/
def high (i : Int) := -(Mask.atTime unmasked exitState (i-2)).c

theorem magnitude (i : Int) (hi : 2≤i) (hc : (source m i).c=0) :
    high i=extra m := by
  rw [after_station m i hi,exit,Mask.atTime_shift] at hc
  simp only [State.shift] at hc
  unfold high
  omega

theorem size : extra m≤wait m ∧ wait m≤32*((m-1)/8+1) := by
  have h : ∀ n : Nat, extra m-(n:Int)≤(Mask.atTime unmasked (exit m) n).c := by
    intro n
    induction n with
    | zero => simp [exit,State.shift,exitState]
    | succ n ih =>
      have e := Mask.step_bounds unmasked (Mask.atTime unmasked (exit m) n)
      rw [show (↑(n+1:Nat):Int)=↑n+1 by omega,Mask.atTime_succ]
      omega
  have e := final_zero m
  rw [endDate,after_station m _ (by omega),show 2+↑(wait m)-2=(wait m:Int) by omega] at e
  refine ⟨by have := h (wait m);omega,?_⟩
  let q : Int := ↑((m-1)/8+1:Nat)
  by_cases l : (wait m:Int)≤32*q
  · unfold q at l
    omega
  have z := monotone (exit m) (32*q) (↑(wait m)-32*q).toNat
  rw [show 32*q+↑(↑(wait m)-32*q).toNat=↑(wait m) by omega,e,Mask.atTime_block] at z
  simp only [exit,exitState,State.shift,extra,q] at z
  omega

end Rule30.Double.Relay.Family
