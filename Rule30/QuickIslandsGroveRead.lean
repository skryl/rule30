import Rule30.QuickIslandsGrovePayload

/-! The exact marked commands, and indefinite production after
the last generated test has left the front of the queue. -/
namespace Rule30.Quick.Islands.Grove

def source (d : Nat) (w : Data) (n : Nat) :=
  go (CTS.initial machine (input d w)) n

def hit (w : Data) (i : Nat) :=
  i<w.length ∧ cell w i=.test ∧ distance w i%10=5

def command (d : Nat) (w : Data) (i : Nat) :=
  ready d w.length+distance w i+9

theorem endpoint (w : Data) : distance w w.length=(writes w).length := by
  simp [distance]

theorem inside {w : Data} {i : Nat} (h : hit w i) :
    distance w i+9<(writes w).length := by
  have l := (order w (i+1) w.length (by have := h.1;omega) (by omega)).1
  rw [advance h.1 h.2.1,endpoint] at l
  omega

theorem shift_source (d : Nat) (w : Data) (r : Nat) :
    source d w (ready d w.length+r)=go (cfg 5 (writes w++stem (stock d))) r := by
  rw [source,add,(setup d w).exact]

theorem after (d : Nat) (w : Data) (k : Nat) :
    Safe (source d w (ready d w.length+(writes w).length)) (10*k)
      (cfg (5+(writes w).length) (stem (stock d+k))) := by
  rw [shift_source,drain,clears _ _ (by decide),List.append_nil]
  have l := residue w w.length
  rw [endpoint] at l
  let p := (5+(writes w).length)%10
  have z : p=0 ∨ p=5 := by dsimp [p];omega
  rw [same (q:=p) (by simp [p]) (stem (stock d)),
      same (q:=p) (by simp [p]) (stem (stock d+k))]
  exact keeps p z _ _ (by unfold stock;omega)

theorem remainder (d : Nat) (w : Data) (j : Nat)
    (l : ready d w.length+(writes w).length≤j) : fine (source d w j) := by
  have e := (after d w (j+1)).quiet (j-(ready d w.length+(writes w).length)) (by omega)
  unfold source at *
  rw [←add,Nat.add_sub_of_le l] at e
  exact e

theorem productive (d : Nat) (w : Data) (j : Nat) : ¬CTS.halted (source d w j) := by
  by_cases a : j<ready d w.length
  · exact ((setup d w).quiet j a).1
  by_cases b : ready d w.length+(writes w).length≤j
  · exact (remainder d w j b).1
  let r := j-ready d w.length
  rw [show j=ready d w.length+r by unfold r;omega,shift_source]
  exact (during 5 (writes w) (stem (stock d)) r (by unfold r;omega)).1

theorem classified (d : Nat) (w : Data) (j : Nat) :
    target.marked (source d w j) ↔ ∃ i,hit w i ∧ j=command d w i := by
  constructor
  · intro h
    have a : ready d w.length≤j := by
      apply Classical.byContradiction;intro g
      exact ((setup d w).quiet j (by omega)).2 h
    have b : j<ready d w.length+(writes w).length := by
      apply Classical.byContradiction;intro g
      exact (remainder d w j (by omega)).2 h
    let r := j-ready d w.length
    rw [show j=ready d w.length+r by unfold r;omega,shift_source,
      check _ _ _ r (by unfold r;omega),positions] at h
    obtain ⟨g,i,l,m,e⟩ := h
    exact ⟨i,⟨l,m,by omega⟩,by unfold command;unfold r at e;omega⟩
  rintro ⟨i,h,rfl⟩
  obtain ⟨l,m,e⟩ := h
  rw [command,Nat.add_assoc,shift_source,check _ _ _ _ (inside ⟨l,m,e⟩),positions]
  exact ⟨by omega, i,l,m,rfl⟩

end Rule30.Quick.Islands.Grove
