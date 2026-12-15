import Rule30.DoublePulseCode
import Rule30.DoubleTimeline
import Rule30.Center

/-!
A 45-tick high interval at one site produces five alternating pairs
immediately to its right. The final ten steering bits therefore act on
a standard prefix, even when the preceding word is arbitrary.
-/
namespace Rule30.Double.Pulse

theorem five_pairs {y : Row} (h : ∀ k<45, run y k 0=true)
    (i t : Nat) (lo : 9*(i+1)≤t) (hi : t≤45) :
    run y t (2*i+1)=false ∧ run y t (2*i+2)=true := by
  induction i generalizing t with
  | zero =>
    have p := Center.reset (x:=y) (i:=0) (t-9)
      (fun k hk => h _ (by omega))
    rw [show t-9+9=t by omega] at p
    exact p
  | succ i ih =>
    have p := Center.reset (x:=y) (i:=2*i+2) (t-9)
      (fun k hk => (ih _ (by omega) (by omega)).2)
    rw [show t-9+9=t by omega] at p
    simpa only [Int.natCast_succ,show 2*((i:Int)+1)=2*i+2 by omega] using p

def rayWord (x n : Nat) (tag : Nat → Fin 4) :=
  path x (80+64*n) (sample n tag)

theorem view (x n : Nat) (tag : Nat → Fin 4) {d : Nat} (lt : d<80+64*n)
    (i : Nat) : world (program x n tag) (-↑d) i=(rayWord x n tag d).testBit i := by
  obtain ⟨q,e⟩ := world.strip (program x n tag) (-↑d) 0
  have a := read_path x n tag lt (world.back e)
  unfold rayWord
  rw [← a]
  simpa only [Int.zero_add] using e i

theorem reset (x n : Nat) (tag : Nat → Fin 4) {j : Nat}
    (le : j≤n) (nz : (tag j).val≠0) :
    (rayWord x n tag (64*j+10) >>> 1)%1024 = 682 := by
  let w := program x n tag
  let y := world w (-↑(64*j+55:Nat))
  have high (k : Nat) (hk : k<45) : run y k 0=true := by
    rw [show run y k=world w (-↑(64*j+(55-k):Nat)) by
      rw [world.after]; exact congrArg (world w) (by omega)]
    change world (program x n tag) _ ↑(0:Nat)=true
    rw [view _ _ _ (by omega), rayWord, path_bit (by omega), sample_at tag le (by omega)]
    simp [slot,show ¬55-k<11 by omega,nz,show 55-k<56 by omega]
  have read (i : Nat) : (rayWord x n tag (64*j+10)).testBit i=run y 45 i := by
    rw [← view _ _ _ (by omega),world.after]
    unfold w
    rw [show -(↑(64*j+55:Nat):Int)+↑(45:Nat)= -↑(64*j+10:Nat) by omega]
  rw [show 1024=2^10 by decide]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases small : k<10
  · have pair := five_pairs high (k/2) 45 (by omega) (by decide)
    have bit : (682:Nat).testBit k=decide (k%2=1) :=
      (show ∀ a : Fin 10, (682:Nat).testBit a.val=decide (a.val%2=1) by decide) ⟨k,small⟩
    rw [decide_eq_true small,Bool.true_and,Nat.testBit_shiftRight,read,bit]
    by_cases odd : k%2=1
    · rw [decide_eq_true odd,show (↑(1+k:Nat):Int)=2*↑(k/2:Nat)+2 by omega]
      exact pair.2
    · rw [decide_eq_false odd,show (↑(1+k:Nat):Int)=2*↑(k/2:Nat)+1 by omega]
      exact pair.1
  rw [decide_eq_false small,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show 682<2^10 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]

end Rule30.Double.Pulse
