import Rule30.QuickCutoffResume

/-!
The diagnostic write takes place four ticks after any transfer.
The same clock enforces the same absolute cutoff, even when the
write is made after the final observed tick.
-/
namespace Rule30.Quick.Return.Cutoff

abbrev time (n : Nat) := 4+8*n+4
def replacement (x n : Nat) (v : Bool) := capture (sweep (word (resume x) n) 4) v
def edit (u : Row) (n : Nat) (v : Bool) := put (run u (time n)) v

variable {x n limit k : Nat}

theorem prepared (h : Safe x) (p : transfer (word (resume x) n)=true) (v : Bool) :
    edit (start x) n v=start (replacement x n v) ∧ Safe (replacement x n v) ∧
      enable (resume (replacement x n v))=v := by
  have r := h.2.stable n
  obtain ⟨a,b,c⟩ := capture_good r p v
  refine ⟨?_,⟨a,b⟩,c⟩
  rw [edit,time,run_add,cycle h,r.partial _ (by decide),capture_state]
  rfl

theorem reenter (h : Safe x) (p : transfer (word (resume x) n)=true) (v : Bool)
    (a : time n≤limit) :
    edit (capped limit x) n v=capped (limit-time n) (replacement x n v) := by
  obtain ⟨e,r,_⟩ := prepared h p v
  exact restart_edit h r a (by unfold time;omega) e

theorem edit_before (h : Safe x) (p : transfer (word (resume x) n)=true) (v : Bool)
    (t : Nat) (a : time n+t≤limit) (i : Int) (hi : -6≤i) :
    run (edit (capped limit x) n v) t i=run (edit (start x) n v) t i := by
  obtain ⟨e,r,_⟩ := prepared h p v
  rw [reenter h p v (by omega),e,keep r _ _ (by omega) _ hi]

private theorem late (h : Safe x) (a : limit<k) (v : Bool) (t : Nat) :
    ∀ i≤(-5:Int), run (put (run (capped limit x) k) v) t i=run (capped limit x) (k+t) i := by
  induction t with
  | zero =>
    intro i hi
    rw [run,put,if_neg (by omega),Nat.add_zero]
  | succ t ih =>
    intro i hi
    rw [←Nat.add_assoc,run,run,step,step,ih _ (by omega),ih _ hi]
    by_cases lo : i< -5
    · rw [ih _ (by omega)]
    rw [show i= -5 by omega]
    by_cases z : t=0
    · rw [z,run,put,if_neg (by decide),Nat.add_zero]
    rw [site h,if_neg (by omega)]
    simp [localRule]

theorem edit_after (h : Safe x) (p : transfer (word (resume x) n)=true) (v : Bool)
    (t : Nat) (a : limit<time n+t) :
    Label.flag (run (edit (capped limit x) n v) t)=false := by
  apply Bool.eq_false_iff.mpr
  intro u
  by_cases b : time n≤limit
  · rw [reenter h p v b] at u
    have := ((flag (prepared h p v).2.1 _ _).mp u).1
    omega
  have e := Label.subset u
  simp only [seen,Bool.and_eq_true] at e
  have m := e.1.1.1.1
  have q := late h (show limit<time n by omega) v (t+1) (-5) (by decide)
  change run (edit (capped limit x) n v) (t+1) (-5)=_ at q
  rw [site h,if_neg (by omega),run,step,show (-5:Int)-1= -6 by decide,
    show (-5:Int)+1= -4 by decide,localRule] at q
  simp only [phase,Bool.and_eq_true] at m
  rw [m.1.1.1.1.1.1,m.1.1.1.1.2] at q
  simp at q

theorem edit_pattern (h : Safe x) (p : transfer (word (resume x) n)=true) (v : Bool)
    (limit t : Nat) (b : Bool) :
    (Label.pattern b).fires (run (edit (capped limit x) n v) t) ↔
      time n+t≤limit ∧ (Label.pattern b).fires (run (edit (start x) n v) t) := by
  by_cases a : time n≤limit
  · obtain ⟨e,r,_⟩ := prepared h p v
    rw [reenter h p v a,e,pattern r]
    exact and_congr (by omega) Iff.rfl
  rw [Label.fires,edit_after h p _ _ (by omega)]
  simp [show ¬time n+t≤limit by omega]

theorem edit_flag (h : Safe x) (p : transfer (word (resume x) n)=true) (v : Bool)
    (limit t : Nat) :
    Label.flag (run (edit (capped limit x) n v) t)=true ↔
      time n+t≤limit ∧ Label.flag (run (edit (start x) n v) t)=true := by
  by_cases a : time n≤limit
  · obtain ⟨e,r,_⟩ := prepared h p v
    rw [reenter h p v a,e,flag r]
    exact and_congr (by omega) Iff.rfl
  rw [edit_after h p _ _ (by omega)]
  simp [show ¬time n+t≤limit by omega]

end Rule30.Quick.Return.Cutoff
