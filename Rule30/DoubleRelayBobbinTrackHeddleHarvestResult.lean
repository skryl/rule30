import Rule30.DoubleRelayBobbinTrackHeddleHarvestStop

/-! Erasing just one live writer suppresses a length-three
append, preserves all four still-unconsumed digits, and changes
the observed entry into the next sweep at the same address. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
set_option Elab.async false

variable (east : Row)

private theorem unchanged (k : Nat) (l : k<11) :
    (state false false (4+k)).tape.head?=some (run (origin east) (date k) 5) :=
  (sweeps east false false k
    (by change 4+k<15;omega)).1

theorem retained (k : Nat) (l : 2≤k) (r : k<6) :
    run (origin east) (date k) 5=event east (date k) 5 := by
  have g : ∀j : Fin 6,2≤j.val →
      (state false false (4+j.val)).tape.head?=(altered j.val).tape.head? := by
    decide +kernel
  apply Option.some.inj
  rw [←unchanged east k (by omega),←edited east k (by omega)]
  exact g ⟨k,r⟩ l

theorem steered :
    run (origin east) 34 5=true ∧ event east 34 5=false ∧
    run (origin east) 89 5=false ∧ event east 89 5=true ∧
    ¬Pace.signal (origin east) 91 ∧ signal east 91 := by
  have a := unchanged east 1 (by decide)
  have b := edited east 1 (by decide)
  have c := unchanged east 6 (by decide)
  have d := edited east 6 (by decide)
  refine ⟨Option.some.inj a.symm,Option.some.inj b.symm,
    Option.some.inj c.symm,Option.some.inj d.symm,?_,?_⟩
  · intro h
    have g := (detect east false false 6 (by decide)).mp h
    exact (show (state false false 10).tape.head?≠some true by decide) g
  exact (alteredContact east 91 (by decide) (by decide)).mpr ⟨6,rfl,rfl⟩

/-- The same receiver ends the new sweep 33 ticks earlier. -/
theorem shortened (n : Nat) (l : n≤11) :
    (done 1 (past (run (origin east)) n) ↔ n=6) ∧
    (done 1 (past (event east) n) ↔ n=6) ∧
    (done 2 (past (run (origin east)) n) ↔ n=11) ∧
    (done 2 (past (event east) n) ↔ n=8) ∧ date 10=date 7+33 := by
  have u : 4+n≤CTS.horizon (start false false) 3 := by
    change 4+n≤15; omega
  unfold origin
  rw [readEnds _ _ _ _ _ u (by decide) (by decide),
    readEnds _ _ _ _ _ u (by decide) (by decide),
    editEnds _ _ _ (by omega) (by decide) (by decide),
    editEnds _ _ _ (by omega) (by decide) (by decide)]
  change (4+n=10 ↔ n=6) ∧ (n=6 ↔ n=6) ∧ (4+n=15 ↔ n=11) ∧
    (n=8 ↔ n=8) ∧ 133=100+33
  omega

/-- Four more complete sweeps of the altered system after the
first, all with the same two physical sites enabling the data. -/
theorem descendants (n : Nat) (l : n<4) :
    let k := 6+2*n
    Pace.Tag.clock (event east (date k))=some true ∧
    Pace.Tag.clock (event east (date (k+1)))=some false ∧
    (altered k).tape=[true,false] ∧
    (altered k).phase.val=0 ∧ CTS.frontier changed (k-1)=k+1 := by
  intro k
  have h : ∀j : Fin 4,let m := 6+2*j.val
      (altered m).tape=[true,false] ∧
      (altered m).phase.val=0 ∧ CTS.frontier changed (m-1)=m+1 ∧
      (altered (m+1)).tape.head?=some false := by decide +kernel
  obtain ⟨a,b,c,d⟩ := h ⟨n,l⟩
  have g : ∀i, i<14 → Pace.Tag.clock (event east (date i))=(altered i).tape.head? := by
    intro i r
    rw [edited east i r,Pace.Tag.clock,(synchronized east _).mpr (by unfold date;omega)]
    rfl
  have m : k<13 := by unfold k;omega
  rw [g _ (by omega),g _ (by omega)]
  have q : (altered k).tape=[true,false] := a
  rw [q]
  exact ⟨rfl,d,rfl,b,c⟩

/-- Sharp endpoint of the edited guarantee. With the all-low
exterior the very next source symbol diverges. -/
theorem limit :
    (altered 14).tape.head?=some true ∧
    event (fun _ => false) 177 5=false := by
  let z : Row := fun _ => false
  have p : Packet.Has (origin z) 2 (137+44) (payload false false) := by
    intro i l
    by_cases e : i<170
    · exact (Settle.launched 170 (payload false false) z).2 i e
    rw [origin,board,Settle.patch,install,if_neg (by omega),if_neg (by omega),
      if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show payload false false<2^170 by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨rfl,?_⟩
  change event z 177 5=false
  rw [show 177=44+(11*12+1) by decide,later,
    sample (restored z) (extend z 137 p) _ (by decide)]
  decide +kernel

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
