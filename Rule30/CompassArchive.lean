import Rule30.CompassMachine

/-!
The measured bit has a permanent address in the growing word.
An explicit inverse reads it using only the suffix starting there.
The proof also permits a prescribed value at every measurement.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Archive
open Watched (Short short Top)
set_option exponentiation.threshold 10000

theorem shift_e (s k : Nat) : E s >>> k=E (s >>> k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,E_bit,E_bit,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,Nat.add_assoc,Nat.add_assoc]

theorem shift_run (s k t : Nat) : evolve s t >>> k=evolve (s >>> k) t := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [evolve,ih,shift_e,evolve]

theorem shift_prepend (s : Nat) : prepend s >>> 2634=s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,prepend,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show control<2^2634 by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or,
    decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel_left]

def inverse (s : Nat) := Watched.peel (s <<< 1) (s.log2+1)

private theorem bounded (s : Nat) : Short s ((E s).log2+1) := by
  have e (n i : Nat) (u : s.log2+1≤n+i) (lo : (E s).log2+1≤i) :
      s.testBit i=false := by
    induction n generalizing i with
    | zero => exact short s i (by omega)
    | succ n ih =>
      have v := short _ _ lo
      rw [E_bit,ih (i+1) (by omega) (by omega),ih (i+2) (by omega) (by omega)] at v
      simpa using v
  intro i hi
  exact e (s.log2+1) _ (by omega) hi

theorem inverse_e (s : Nat) : inverse (E s)=s := by
  apply Watched.peel_sound (c:=false) _ (bounded s)
  intro i
  rw [Watched.tick_next,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
      Nat.add_sub_cancel,E_bit]
  rfl

def restore : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => inverse (restore t x)

theorem restore_eq (s t : Nat) : restore t (evolve s t)=s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [evolve,restore,ih,inverse_e]

def tagged (s : Nat) (b : Bool) :=
  let y := evolve (prepend s) 953
  if y.testBit 1977=b then y else y ^^^ (1 <<< 1977)

def commit (s : Nat) (b : Bool) := evolve (tagged s b) 1681

theorem actual (s : Nat) : commit s (bitAt s)=next s := by
  unfold commit tagged bitAt next
  dsimp only
  rw [if_pos rfl,← evolve_add]

theorem tagged_bit (s : Nat) (b : Bool) (i : Nat) :
    (tagged s b).testBit i=if i=1977 then b else (evolve (prepend s) 953).testBit i := by
  unfold tagged
  dsimp only
  split
  · rename_i e
    split <;> first | subst i;exact e | rfl
  rename_i e
  rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases eq : i=1977
  · subst i
    cases b <;> cases h : (evolve (prepend s) 953).testBit 1977 <;> simp_all
  simp [eq,Ne.symm eq]

theorem skip (s : Nat) (b : Bool) : commit s b >>> 2634=evolve s 2634 := by
  have h : tagged s b >>> 2634=evolve (prepend s) 953 >>> 2634 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,tagged_bit,if_neg (by omega)]
  rw [commit,shift_run,h,shift_run,shift_prepend,← evolve_add]

def previous (y : Nat) := restore 2634 (y >>> 2634)

theorem previous_ok (s : Nat) (b : Bool) : previous (commit s b)=s := by
  rw [previous,skip,restore_eq]

theorem injective {s t : Nat} (h : next s=next t) : s=t := by
  rw [←actual,←actual t] at h
  simpa only [previous_ok] using congrArg previous h

def address (age : Nat) := 1977+2634*age
def readSuffix (age z : Nat) := (restore (1681+2634*age) z).testBit 0
def read (age z : Nat) := readSuffix age (z >>> address age)

def log (s : Nat) (data : Nat → Bool) : Nat → Nat
  | 0 => s
  | n+1 => commit (log s data n) (data n)

theorem suffix (s : Nat) (data : Nat → Bool) (n age : Nat) :
    log s data (n+1+age) >>> address age =
      evolve (tagged (log s data n) (data n) >>> 1977) (1681+2634*age) := by
  induction age with
  | zero => rw [Nat.add_zero,address,Nat.mul_zero,Nat.add_zero,Nat.add_zero,log,commit,shift_run]
  | succ age ih =>
    rw [← Nat.add_assoc,log,show address (age+1)=2634+address age by unfold address;omega,
      Nat.shiftRight_add,skip,shift_run,ih,← evolve_add,Nat.mul_succ,Nat.add_assoc]

theorem recover (s : Nat) (data : Nat → Bool) (n age : Nat) :
    read age (log s data (n+1+age))=data n := by
  rw [read,readSuffix,suffix,restore_eq,Nat.testBit_shiftRight,Nat.add_zero,
      tagged_bit,if_pos rfl]

theorem actual_log (w k : Nat) :
    log (startWord w) (fun i => bitAt (word w i)) k=word w k := by
  induction k with
  | zero => rfl
  | succ n ih => rw [log,ih,actual,word]

theorem stored (w n age : Nat) :
    read age (word w (n+1+age))=run (input w) (2634*n+953) 296 := by
  rw [measure,← actual_log w (n+1+age)]
  exact recover _ _ _ _

theorem top_E {s k : Nat} (h : Top s k) : Top (E s) k := by
  constructor
  · rw [E_bit,h.1,h.2 _ (by omega),h.2 _ (by omega)]
    rfl
  intro i hi
  rw [E_bit,h.2 _ hi,h.2 _ (by omega),h.2 _ (by omega)]
  rfl

theorem top_run {s k : Nat} (h : Top s k) (n : Nat) : Top (evolve s n) k := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => rw [evolve];exact ih (top_E h)

theorem grows {s k : Nat} (h : Top s k) (b : Bool) :
    Top (commit s b) (k+2634) := by
  have u := top_run h 2634
  rw [← skip s b] at u
  constructor
  · have e := u.1
    rw [Nat.testBit_shiftRight,Nat.add_comm] at e
    exact e
  intro i hi
  have e := u.2 (i-2634) (by omega)
  rwa [Nat.testBit_shiftRight,show 2634+(i-2634)=i by omega] at e

theorem unbounded {w k : Nat} (h : Top w k) (n : Nat) :
    Top (word w n) (k+202+2634*n) := by
  induction n with
  | zero =>
    rw [word,Nat.mul_zero,Nat.add_zero]
    have q (i : Nat) (hi : 202≤i) : (startWord w).testBit i=w.testBit (i-202) := by
      rw [startWord,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show body<2^202 by decide +kernel)
          (Nat.pow_le_pow_right (by decide) hi)),Bool.false_or,decide_eq_true hi,Bool.true_and]
    refine ⟨by rw [q _ (by omega),Nat.add_sub_cancel,h.1],fun i hi => ?_⟩
    rw [q _ (by omega),h.2 _ (by omega)]
  | succ n ih =>
    rw [word,Nat.mul_succ,← Nat.add_assoc,← actual]
    exact grows ih _

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Archive
