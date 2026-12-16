import Rule30.CanalBallotThreeCircuit

/-! A positive result always produces the identical canonical packet.
Every nontrivial quiet branch locks at the same phase and word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three
set_option Elab.async false

variable {x : Row} {p u v w : Bool} {t : Nat}

theorem One.clear (h : One x p) (u v w : Bool) (l : t<82) :
    ¬hit (path x u v w t) 0 := by
  rw [path,if_pos l]
  split
  · simpa using (h.secondAt u).1 t (by omega) 0
  simpa using (h.thirdAt u v).1 (t-62) (by omega) 0

theorem after (x : Row) (u v w : Bool) (i : Nat) :
    path x u v w (82+i)=run (three x u v w) i := by
  rw [path,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem One.send (h : One x p) (e : answer p u v w=true) :
    Pulse (path x u v w 158) 0 ∧ ∀i<158,¬hit (path x u v w i) 0 := by
  obtain ⟨r,g⟩ := setup (h.thirdAt u v).2 18 w
  have q := finish p u v w
  rw [test,if_pos e] at q
  obtain ⟨m,f,z⟩ := Screen.transmit (Screen.ordinary (three x u v w) 0 _ _) r g q
  refine ⟨⟨f.phase (by decide),z⟩,?_⟩
  intro i l
  by_cases b : i<82
  · exact h.clear u v w b
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
  rw [after]
  simpa using m j (by omega) 0

theorem One.closed (h : One x p) (e : answer p u v w=false) (b : filled p u v w=true) :
    Off (three x u v w) 0 ∧
    Locked (run (three x u v w) (wait p u v)) 0 (156+wait p u v) := by
  obtain ⟨r,g⟩ := setup (h.thirdAt u v).2 18 w
  have q := finish p u v w
  rw [test,e,if_neg (by decide),if_pos b] at q
  obtain ⟨a,f⟩ := Screen.transmit (Screen.ordinary (three x u v w) 0 _ _) r g q
  rw [Nat.zero_add] at f
  exact Train.disabled a f (by cases p <;> cases u <;> cases v <;> decide)

theorem One.stop (h : One x p) (e : answer p u v w=false)
    (b : filled p u v w=true) (i : Nat) : ¬hit (path x u v w i) 0 := by
  by_cases r : i<82
  · exact h.clear u v w r
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
  rw [after]
  exact (h.closed e b).1 0 j

theorem genuine (x : Row) : path x false false false=run x := by
  funext i
  simp only [path,three,two,one,Gate.ordinary,←run_add]
  split
  · rfl
  split
  · rw [show 62+(i-62)=i by omega]
  rw [show 62+20+(i-82)=i by omega]

theorem follows (x : Row) (u v w : Bool) (i : Nat) (j : Int) (l : j≤0) :
    path x u v w (i+1) j=Rule30.step (path x u v w i) j := by
  by_cases a : i<61
  · rw [path,if_pos (by omega),path,if_pos (by omega),run]
  by_cases b : i=61
  · subst i
    change Gate.switch (run (one x u) 62) 26 v j=run (one x u) 62 j
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  by_cases c : i<81
  · rw [path,if_neg (by omega),if_pos (by omega),path,if_neg (by omega),
      if_pos (by omega),show i+1-62=i-62+1 by omega,run]
  by_cases d : i=81
  · subst i
    change Gate.switch (run (two x u v) 20) 19 w j=run (two x u v) 20 j
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 82≤i by omega)
  rw [Nat.add_assoc,after,after,run]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three
