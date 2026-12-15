import Rule30.ForwardLoomSeamSource

/-! The first positive command is the second bit of a generated
01. Its command number depends on all intervening vacancies. -/
namespace Rule30.ForwardLoom.Seam

def Verdict (s : State) (w : Word) : Option Nat → Prop
  | some i => i≤w.length ∧ First s (count w i+1)
  | none => ∃m,Path s (count w w.length+2) (repeatAt m)

private theorem move {q b : Bool} {w : Word} {n : Nat}
    (h : hit q b=false)
    (ih : Verdict (entry (turn q b) w (n+b.toNat)) w (first (turn q b) w)) :
    Verdict (entry q (b::w) n) (b::w) (first q (b::w)) := by
  have e := transition q b w n h
  rw [first,if_neg (by simp [h])]
  cases z : first (turn q b) w <;> rw [z,Verdict] at ih
  · obtain ⟨m,r⟩ := ih
    simp only [Option.map_none,Verdict,List.length_cons,count,Nat.add_assoc]
    exact ⟨m,e.join r⟩
  obtain ⟨l,r⟩ := ih
  simp only [Option.map_some,Verdict,List.length_cons,count,Nat.add_assoc]
  exact ⟨by omega,e.reports r⟩

theorem classify (q : Bool) (w : Word) (n : Nat) :
    Verdict (entry q w n) w (first q w) := by
  induction w generalizing q n with
  | nil =>
    cases q
    · exact ⟨Nat.le_refl 0,reject (pile n)⟩
    exact ⟨n,end_accept n⟩
  | cons b w ih =>
    by_cases h : hit q b=false
    · exact move h (ih _ _)
    cases q <;> cases b <;> try contradiction
    exact ⟨Nat.zero_le _,reject (pad++train w++pile n)⟩

variable {w : Word} {i : Nat}

theorem firstMark (h : first false w=some i) :
    i≤w.length ∧ First (start w) (whereAt w i) := by
  have r := classify false w 0
  rw [h,Verdict] at r
  exact ⟨r.1,(firstPass w).reports r.2⟩

theorem persists (h : first false w=none) :
    ∃m,Path (start w) (steps w+(count w w.length+2)) (repeatAt m) := by
  have r := classify false w 0
  rw [h,Verdict] at r
  obtain ⟨m,e⟩ := r
  exact ⟨m,(firstPass w).join e⟩

theorem noMark (h : first false w=none) : Safe (start w) := by
  obtain ⟨m,r⟩ := persists h
  exact r.silent (forever m)

theorem source (w : Word) :
    Halts CTS.next marked (start w) ↔ ∃i,first false w=some i := by
  constructor
  · rintro ⟨t,e⟩
    cases h : first false w
    · exact False.elim (noMark h t e)
    exact ⟨_,rfl⟩
  rintro ⟨i,e⟩
  exact ⟨_,(firstMark e).2.1⟩

end Rule30.ForwardLoom.Seam
