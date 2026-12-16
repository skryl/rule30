import Rule30.DoubleRelayBobbinTrackLatchJitterTapeRun

/-! Recover a complete unknown-length record directly from two dates.
Look for two consecutive vacant octal positions after the tape. This
can never report a short prefix as a whole tape. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape.Pair
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def Fits (x : Nat) (v : Word) := 2^(3*v.length+6)∣x+Queue.body v

def invert (x : Nat) : Option Word :=
  if x%64=0 then some []
  else if x%8=4 then (invert ((x+4)/8)).map (false::·)
  else if x%8=2 then (invert ((x+6)/8)).map (true::·)
  else none
termination_by x
decreasing_by all_goals omega

def read (s : Bool) (d : Nat) := invert (payment s d)

theorem digit (x : Nat) (a : Bool) (v : Word) :
    Fits x (a::v) ↔ (x+(4+2*a.toNat))%8=0 ∧ Fits ((x+(4+2*a.toNat))/8) v := by
  let y := x+(4+2*a.toNat)
  unfold Fits
  rw [List.length_cons,Queue.body,←Nat.add_assoc x (4+2*a.toNat) _,show 3*(v.length+1)+6=3+(3*v.length+6) by omega,
    Nat.pow_add,show 2^3=8 by decide]
  change 8*2^(3*v.length+6) ∣ y+8*Queue.body v ↔ _
  constructor
  · rintro ⟨m,k⟩
    rw [Nat.mul_assoc] at k
    exact ⟨by change y%8=0;omega,m,by change y/8+Queue.body v=_;omega⟩
  rintro ⟨d,m,k⟩
  change y%8=0 at d
  change y/8+Queue.body v=_ at k
  exact ⟨m,by rw [Nat.mul_assoc];omega⟩

theorem parses (x : Nat) (v : Word) : invert x=some v ↔ Fits x v := by
  induction v generalizing x with
  | nil =>
    change invert x=some [] ↔ 64∣x+0
    rw [Nat.add_zero,Nat.dvd_iff_mod_eq_zero,invert]
    split
    · exact iff_of_true rfl (by assumption)
    rename_i h
    apply iff_of_false _ h
    split
    · cases invert ((x+4)/8) <;> simp
    split
    · cases invert ((x+6)/8) <;> simp
    simp
  | cons a v ih =>
    rw [digit,invert]
    cases a <;> simp only [Bool.toNat_true,Bool.toNat_false] <;>
      split <;> try (simp;omega)
    all_goals
      split
      · simp [ih] <;> try omega
      split
      · simp [ih] <;> try omega
      simp
      omega

private theorem clash (v w : Word) (m : Nat) :
    Queue.body v+Queue.body w+4≠2^(3*v.length+6)*m := by
  intro h
  have a := Strobe.octal_digit v
  have b := Strobe.octal_digit w
  by_cases z : v=[]
  · subst v
    change 0+Queue.body w+4=64*m at h
    omega
  have l := List.length_pos_iff.mpr z
  obtain ⟨k,g⟩ := Nat.pow_dvd_pow 2 (show 7≤3*v.length+6 by omega)
  rw [g,Nat.mul_assoc] at h
  have c := Strobe.octal_digit (v.drop 1)
  have d := Strobe.octal_digit (w.drop 1)
  rw [←Strobe.octal] at c d
  omega

variable {s : Bool} {d z : Nat} {u v w : Word}

theorem unique (h : Relation s d z u v)
    (same : z<u.length → Queue.body (u.drop z)%16=Queue.body v%16)
    (t : Fits (payment s d) w) : u=w := by
  by_cases l : w.length<z
  · have a : 2^(3*w.length+3)∣payment s d+Queue.body w :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) t
    have b : 2^(3*w.length+3)∣payment s d+Queue.body u := by
      rw [h]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
    obtain ⟨j,r⟩ := a
    obtain ⟨k,g⟩ := b
    apply Queue.Fast.tape
    have y : Queue.body u+2^(3*w.length+3)*j=Queue.body w+2^(3*w.length+3)*k := by omega
    have q := congrArg (fun x => x%2^(3*w.length+3)) y
    simp only [Nat.add_mul_mod_self_left] at q
    rw [q,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Queue.bounded _)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  obtain ⟨j,r⟩ := t
  unfold Relation at h
  have y : Queue.body w+2^(3*z)*(Queue.body v+bias s)=
      Queue.body u+2^(3*w.length+6)*j := by omega
  rw [show 3*w.length+6=3*z+(3*(w.drop z).length+6) by rw [List.length_drop];omega,
    Nat.pow_add 2 (3*z) _,Nat.mul_assoc] at y
  have q := congrArg (fun x => x/2^(3*z)) y
  dsimp only at q
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Strobe.octal,Strobe.octal] at q
  cases s with
  | false =>
    have := Queue.twice (w.drop z)
    have := Queue.twice (u.drop z)
    have := Queue.twice v
    obtain ⟨k,g⟩ := Nat.pow_dvd_pow 2 (show 1≤3*(w.drop z).length+6 by omega)
    rw [g,Nat.mul_assoc] at q
    simp only [bias,Bool.false_eq_true,if_false] at q
    omega
  | true =>
    simp only [bias,if_true] at q
    by_cases e : z<u.length
    · have a := same e
      have b := Strobe.octal_digit (w.drop z)
      obtain ⟨k,g⟩ := Nat.pow_dvd_pow 2 (show 4≤3*(w.drop z).length+6 by omega)
      rw [g,Nat.mul_assoc] at q
      omega
    rw [show u.drop z=[] by exact List.drop_eq_nil_of_le (by omega),Queue.body] at q
    exact (clash (w.drop z) v j (by omega)).elim

theorem enough (h : Relation s d z u v) (l : u.length+2≤z) : read s d=some u := by
  rw [read,parses,Fits,h]
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape.Pair
