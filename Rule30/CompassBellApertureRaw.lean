import Rule30.CompassBellAperturePace

/-!
The input operands occupy two raw sites. With widths fixed all
other sites agree. The common margin is a closed expression in h
and m+n. For matching major lengths, every ten-tick launch through
the first possible decision has its correct physical response.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Physical

open Watched (alarm)
open Watched.Control.Twelve

private theorem expression (h u : Nat) :
    delay h u+6*u=6*(2^h*u)+6*h := by
  induction h with
  | zero => simp [delay]
  | succ h ih => rw [delay,Nat.pow_succ',Nat.mul_assoc];omega

theorem common (h m n : Nat) :
    margin h m n=(4*2^h-1)*(m+n)+3*2^h+h+2-(m+n)/2 := by
  have e := expression h (2*(m+n)+1)
  have p : 0<2^h := Nat.pow_pos (by decide)
  have a (k : Nat) : 2^h*(2*(m+n)+k)=2*(2^h*(m+n))+2^h*k := by
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (2^h) 2,Nat.mul_assoc]
  rw [a,Nat.mul_one] at e
  rw [margin,launch,turns,a,Nat.sub_mul,Nat.one_mul,Nat.mul_assoc 4]
  have b : m+n≤2^h*(m+n) := by
    simpa using Nat.mul_le_mul_right (m+n) p
  omega

private theorem inside (p q : Bool) (k : Nat) (a : k≠8) (b : k≠9) :
    (payload p q).testBit k=(221:Nat).testBit k := by
  by_cases e : k<10
  · have u : ∀ i : Fin 10, ∀ s t : Bool, i.val≠8 → i.val≠9 →
        (payload s t).testBit i=(221:Nat).testBit i := by decide +kernel
    exact u ⟨k,e⟩ _ _ a b
  have s : payload p q<2^10 := by cases p <;> cases q <;> decide +kernel
  have f := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤k)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s f),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 221<2^10) f)]

private theorem before {j d : Nat} (a : j<12*d) (x : Nat) :
    (pack d x).testBit j=(1992:Nat).testBit (j%12) := by
  have z : Watched.Match (pack d x >>> (12*(j/12))) 1992 12 :=
    Watched.Match.same (Watched.Control.Twelve.count d x (by omega))
  have e := z (j%12) (by omega)
  rw [Nat.testBit_shiftRight,show 12*(j/12)+j%12=j by omega] at e
  exact e

theorem apart (c m n : Nat) (p q u v : Bool) (i : Int)
    (a : i≠33+↑(12*depth c m)) (b : i≠34+↑(12*depth c m)) :
    row c m n p q i=row c m n u v i := by
  by_cases lo : i≤0
  · obtain ⟨k,rfl⟩ : ∃ k : Nat, i= -↑k := ⟨(-i).toNat,by omega⟩
    simp only [row,Cargo.runFrom,Watched.Control.Twelve.start,launchBits,Watched.Control.left]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  by_cases h : j<12*(depth c m+2)
  · simp only [row,Cargo.runFrom,Watched.Control.Twelve.start,launchBits,Watched.Control.right,
      before h]
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j=12*(depth c m+2)+k :=
    ⟨j-12*(depth c m+2),by omega⟩
  rw [row,row,Cargo.runFrom,Cargo.runFrom,Watched.Control.Twelve.atSite,Watched.Control.Twelve.atSite,
    inside p q _ (by omega) (by omega),inside u v _ (by omega) (by omega)]

theorem responds (h m : Nat) (p q : Bool) (i : Nat) (a : i≤launch h m m) :
    alarm.fires (run (board h m m p q) (70+10*i+1)) ↔ Mark (At (source h m m p q) i) := by
  by_cases b : p=q
  · subst q
    have g := silent h m p
    exact iff_of_false (fun e => g.2 ⟨_,e⟩) (fun e => g.1 ⟨_,e⟩)
  obtain ⟨s,r⟩ := timed h m b
  rcases Nat.lt_or_eq_of_le a with k|k
  · exact iff_of_false (r.2 _ (by omega)) (s.2 _ k)
  rw [k]
  exact iff_of_true r.1 s.1

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Physical
