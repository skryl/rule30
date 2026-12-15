import Rule30.WatchHeadCanalBetweenSweep

/-! Evolve each reconstructed strip with its observed endpoints. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between
variable {x : Row} {d : Int} {t i j : Nat}

theorem width (t : Nat) : (panel t).length=40 := by
  induction t with
  | zero => simp [panel]
  | succ t ih => simp [panel,combine,ih]; decide

theorem Seen.replay (s : Seen x d) (r : Choice x d j) (q : t≤64) (l : i<40) :
    pin (panel t) j i=run x t (d-↑i-1) := by
  induction t generalizing i with
  | zero =>
    rw [pin,getElem!_pos (panel 0) i (by rw [width];omega)]
    simp only [panel,List.getElem_ofFn]
    rw [front (by rw [(lengths i).1];omega)]
    exact (s.fan r (by omega : i+0<40)).2
  | succ t ih =>
    have z := width t
    have he : pin (all (clock t)::panel t) j i=run x t (d-↑i-1+1) := by
      cases i with
      | zero =>
        simp only [pin,getElem!_pos (all (clock t)::panel t) 0 (by simp),
          List.getElem_cons_zero,uniform r.1,Int.natCast_zero,Int.sub_zero,Int.sub_add_cancel]
        exact (s.east t (by omega)).symm
      | succ i =>
        rw [show d-↑(i+1:Nat)-1+1=d-↑i-1 by omega,←ih (by omega) (by omega)]
        simp only [pin,List.getElem!_eq_getElem?_getD,List.getElem?_cons_succ]
    have a : i<((panel t).tail ++ [all (clock (t+1))]).length := by simp [z,l]
    have hw : pin ((panel t).tail ++ [all (clock (t+1))]) j i=run x t (d-↑i-1-1) := by
      by_cases m : i<(panel t).tail.length
      · have u := m
        rw [List.length_tail] at u
        rw [pin,getElem!_pos _ i a,List.getElem_append_left m,List.getElem_tail,
          show d-↑i-1-1=d-↑(i+1:Nat)-1 by omega,←ih (i:=i+1) (by omega) (by omega),
          pin,getElem!_pos (panel t) (i+1) (by omega)]
      have v : (panel t).tail.length=39 := by simp [z]
      rw [pin,getElem!_pos _ i a,List.getElem_append_right (Nat.le_of_not_gt m),
        show d-↑i-1-1=d-41 by omega,s.west t (by omega)]
      have e : i-(panel t).tail.length=0 := by omega
      simp only [List.getElem_cons,e]
      exact uniform r.1 _
    rw [panel,join a (by omega) (by simp;omega),hw,ih (by omega) l,he,run,Rule30.step]

theorem Seen.valid (s : Seen x d) (r : Choice x d j) (q : t≤65) :
    (conflicts t).testBit j=false := by
  induction t with
  | zero => simp [conflicts]
  | succ t ih =>
    rw [conflicts,Nat.testBit_or,ih (by omega),Bool.false_or]
    split
    · rename_i h
      rw [Nat.testBit_xor,uniform r.1,front (by rw [width];decide),
        s.replay r (by omega) (by decide),Int.natCast_zero,Int.sub_zero,s.high q h]
      exact Bool.xor_self _
    simp

private theorem same {a b : Bool} (e : (a ^^ b)=false) : a=b := by
  cases a <;> cases b <;> simp at e ⊢

private theorem clean {n : Nat} (q : i<n) (u : (drift n).testBit j=false) :
    pin (panel 12) j i=(all (ground 12 (i+1))).testBit j := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [drift,Nat.testBit_or,Nat.testBit_xor,Bool.or_eq_false_iff] at u
    by_cases h : i=k
    · subst i
      exact same u.2
    exact ih (by omega) u.1

set_option exponentiation.threshold 65536 in
theorem Seen.inside (s : Seen x d) (l : i<40) :
    run x 12 (d-↑i-1)=ground 12 (i+1) := by
  obtain ⟨j,r⟩ := s.pick
  have e := congrArg (fun k : Nat => k.testBit j) certify
  dsimp only at e
  have a : (mask 16).testBit j=true := uniform r.1 true
  rw [Nat.testBit_and,Nat.testBit_xor,a,s.valid r (by decide),Bool.xor_false,Bool.and_true] at e
  have v := clean l (j:=j) (by simpa using e)
  rwa [s.replay r (by decide) l,uniform r.1] at v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between
