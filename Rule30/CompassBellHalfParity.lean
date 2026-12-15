import Rule30.CompassBellHalfModes

/-!
The converse direction. Every silent unit queue has a valid mode
and either zero tokens or a power of two. A pending A distinguishes
phase two from phase zero, with the same transducer in both cases.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Halve
open List (replicate)
open Queue.Half (power)

private theorem bCount (i : Nat) : count (replicate (i+1) true)=(.runB,i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ',more,ih];rfl

private theorem baCount (i j : Nat) :
    count (replicate (i+1) true++replicate (j+1) false)=(.tailA,i+1+(j+1)) := by
  induction j with
  | zero => rw [List.replicate_one,more,bCount];rfl
  | succ j ih => rw [List.replicate_succ' (n:=j+1) (a:=false),←List.append_assoc,more,ih];rfl

private theorem evenCount (i : Nat) :
    count (replicate (2*(i+1)) false)=(.evenA,i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,List.replicate_succ',more,List.replicate_succ',more,ih]
    rfl

private theorem oddCount (i : Nat) :
    count (replicate (2*(i+1)+1) false)=(.oddA,i+1+1) := by
  rw [List.replicate_succ',more,evenCount];rfl

private theorem abCount (i j : Nat) :
    count (replicate (2*(i+1)) false++replicate (j+1) true)=(.evenB,i+1+(j+1)) := by
  induction j with
  | zero => rw [List.replicate_one,more,evenCount];rfl
  | succ j ih => rw [List.replicate_succ' (n:=j+1) (a:=true),←List.append_assoc,more,ih];rfl

private theorem oddBCount (i j : Nat) :
    count (replicate (2*i+1) false++replicate (j+1) true)=(.oddB,i+1+(j+1)) := by
  induction j with
  | zero =>
    rw [List.replicate_one (a:=true),more]
    cases i with
    | zero => rfl
    | succ i => rw [oddCount];rfl
  | succ j ih => rw [List.replicate_succ' (n:=j+1) (a:=true),←List.append_assoc,more,ih];rfl

private theorem powers {j : Nat} (p : power j) :
    j=1 ∨ ∃ i, j=2*(i+1) ∧ power (i+1) := by
  obtain ⟨_|k,rfl⟩ := p
  · exact .inl rfl
  have u := Nat.two_pow_pos k
  exact .inr ⟨2^k-1,by rw [Nat.pow_succ];omega,⟨k,by omega⟩⟩

private theorem onlyA {j : Nat} (p : power j) : ok false (count (replicate j false)) := by
  rcases powers p with rfl|⟨i,rfl,e⟩
  · exact ⟨rfl,.inr p⟩
  rw [evenCount]
  exact ⟨rfl,.inr e⟩

theorem allowed0 {w : Bits} (h : Quiet w) : ok false (count w) := by
  cases h with
  | nil => exact ⟨rfl,.inl rfl⟩
  | ba i j p =>
    cases i with
    | zero => rw [Nat.zero_add] at p;exact onlyA p
    | succ i =>
      cases j with
      | zero => rw [List.replicate_zero,List.append_nil,bCount];exact ⟨rfl,.inr p⟩
      | succ j => rw [baCount];exact ⟨rfl,.inr p⟩
  | ab i j p =>
    cases i with
    | zero =>
      cases j with
      | zero => exact ⟨rfl,.inl rfl⟩
      | succ j =>
        rw [Nat.zero_add] at p
        change ok false (count (replicate (j+1) true))
        rw [bCount];exact ⟨rfl,.inr p⟩
    | succ i =>
      cases j with
      | zero => rw [List.replicate_zero,List.append_nil,evenCount];exact ⟨rfl,.inr p⟩
      | succ j => rw [abCount];exact ⟨rfl,.inr p⟩

private theorem countedOdd {i : Nat} (p : power (i+1)) :
    ok true (count (replicate (2*i+1) false)) := by
  cases i with
  | zero => exact ⟨rfl,.inr p⟩
  | succ i => rw [oddCount];exact ⟨rfl,.inr p⟩

theorem allowed2 {w : Bits} (h : Quiet (false::w)) : ok true (count w) := by
  generalize e : false::w=u at h
  cases h with
  | nil => contradiction
  | ba i j p =>
    cases i with
    | succ i => simp [List.replicate_succ] at e
    | zero =>
      rw [List.replicate_zero,List.nil_append] at e
      rw [Nat.zero_add] at p
      rcases powers p with rfl|⟨i,rfl,g⟩
      · simp at e;rw [e];exact ⟨rfl,.inl rfl⟩
      rw [Nat.mul_succ,List.replicate_succ] at e
      rw [(List.cons.inj e).2]
      exact countedOdd g
  | ab i j p =>
    cases i with
    | zero =>
      cases j with
      | zero => simp at e
      | succ j => simp [List.replicate_succ] at e
    | succ i =>
      rw [Nat.mul_succ,List.replicate_succ,List.cons_append] at e
      rw [(List.cons.inj e).2]
      cases j with
      | zero =>
        rw [List.replicate_zero,List.append_nil]
        exact countedOdd p
      | succ j => rw [oddBCount];exact ⟨rfl,.inr p⟩

theorem phase0 (w : Bits) : ¬marks 0 w ↔ ok false (count w) :=
  (quiet w).trans ⟨allowed0,(counted w).zero⟩

theorem phase2 (w : Bits) : ¬marks 2 w ↔ ok true (count w) := by
  rw [←pending,quiet]
  exact ⟨allowed2,(counted w).two⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Halve
