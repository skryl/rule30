import Rule30.TwoProbeWallCycle

/-! Exact termination in either direction. No limit on the number of crossings. -/
namespace Rule30.Two.ProbeWall
set_option Elab.async false

variable {Q : Type} (p : Q → Instr Q)

theorem reflects (t : Nat) (s : Config Q) (h : Stops (next p) (base t s)) :
    Halts (step p) (stopped p) s := by
  obtain ⟨k,e⟩ := h
  induction k using Nat.strongRecOn generalizing s t with
  | ind k ih =>
    by_cases b : stopped p s
    · exact ⟨0,b⟩
    obtain ⟨l,g,r⟩ := (moveSource p t s b).sooner e
    obtain ⟨m,w⟩ := ih l g (t+1) (step p s) r
    exact ⟨m+1,w⟩

theorem complete (t : Nat) (s : Config Q) (h : Halts (step p) (stopped p) s) :
    Stops (next p) (base t s) := by
  obtain ⟨n,e⟩ := h
  induction n generalizing s t with
  | zero => exact ⟨0,halted p t s e⟩
  | succ n ih =>
    by_cases h : stopped p s
    · exact ⟨0,halted p t s h⟩
    exact (moveSource p t s h).prepend (ih (t+1) (step p s) e)

theorem loaded (s : Config Q) :
    Path (next p) (view (2^s.x*3^s.y) (origin s.pc)) (base 0 s) := by
  have h : 0 < 2^s.x * 3^s.y := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have e := load p s.pc h
  simpa [base,value,code,Nat.mul_assoc] using e

theorem exactStop (s : Config Q) :
    Stops (walk p (2^s.x*3^s.y)) (origin s.pc) ↔ Halts (step p) (stopped p) s := by
  simp only [Stops,exactView]
  constructor
  · rintro ⟨k,e⟩
    obtain ⟨l,_,r⟩ := (loaded p s).sooner e
    exact reflects p 0 s ⟨l,r⟩
  · exact fun h => (loaded p s).prepend (complete p 0 s h)

end Rule30.Two.ProbeWall
