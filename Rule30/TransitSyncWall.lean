import Rule30.TransitSyncCheck

/-!
Every column of the 16-phase strip has a predecessor that sometimes
forces it, except the first and four further columns. At each exception
a phase shift preserving the shorter prefix supplies either next bit.
-/
namespace Rule30.Transit.Sync
open Plan.Packed (ones ones_bit)

variable {p i n d : Nat}

theorem wall_mod (p : Nat) : wall (p%16) = wall p := by simp [wall]

theorem wall_add (p u : Nat) : wall (p%16+u)=wall (p+u) := by
  rw [wall,wall,Nat.mod_add_mod]

theorem high (p : Nat) : (wall p).testBit 0=true := by
  simpa only [wall_mod] using (checked.1 ⟨p%16,by omega⟩).1

theorem next (p : Nat) : advance (wall p) = wall (p+1) := by
  simpa only [wall_mod,wall_add] using (checked.1 ⟨p%16,by omega⟩).2

theorem column (p : Nat) (hi : i+2<width) :
    (wall (p+1)).testBit (i+2)=
      localRule ((wall p).testBit i) ((wall p).testBit (i+1)) ((wall p).testBit (i+2)) := by
  simp [← next p,advance,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftLeft,hi,localRule]

theorem one (p : Nat) : (wall (p+1)).testBit 1=true := by
  simp [← next p,advance,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftLeft,high,width]
  left;simpa using high p

private theorem lights_on (h : (lights n).testBit i = true) :
    ∃ s, s<n ∧ (wall s).testBit i=true := by
  induction n with
  | zero => simp [lights] at h
  | succ n ih =>
    rw [lights,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a | b
    · obtain ⟨s,u,v⟩ := ih a
      exact ⟨s,by omega,v⟩
    exact ⟨n,by omega,b⟩

theorem alternative (p : Nat) (lt : i<width) :
    (∃ d, d<16 ∧ (wall (p+d)).testBit i=true) ∨ ∃ d, free (i+1) d := by
  have q := congrArg (fun w : Nat => w.testBit i) checked.2.1
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,ones_bit,
    decide_eq_true lt,decide_eq_true_eq] at q
  rcases q with h | (((h | h) | h) | h)
  · obtain ⟨s,u,v⟩ := lights_on h
    let j := (s+16-p%16)%16
    have e : (p+j)%16=s%16 := by unfold j; omega
    exact .inl ⟨j, by unfold j;omega, by rwa [wall,e]⟩
  · subst i; exact .inr ⟨1,checked.2.2.1⟩
  · subst i; exact .inr ⟨2,checked.2.2.2.1⟩
  · subst i; exact .inr ⟨4,checked.2.2.2.2.1⟩
  subst i; exact .inr ⟨8,checked.2.2.2.2.2⟩

theorem free.shift (q : free n d) (p : Nat) (le : i≤n) :
    ((wall (p+d)).testBit i ^^ (wall p).testBit i) = decide (n=i) := by
  have h := congrArg (fun w : Nat => w.testBit i) (q ⟨p%16,by omega⟩)
  simp only [wall_add,wall_mod,Nat.testBit_and,Nat.testBit_xor,ones_bit,
    decide_eq_true (show i<n+1 by omega),Bool.and_true,Nat.testBit_two_pow] at h
  exact h

end Rule30.Transit.Sync
