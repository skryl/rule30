import Rule30.FlareBeamTable

/-! Lift a packed finite check to the complete Rule 30 half-line. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

set_option exponentiation.threshold 1024
variable {p : Nat} {e : Check} {h : Int}

private theorem mask (x : Row) (h : Int) (s n : Nat) (f : s+n≤400) :
    ((wrd x h 400 >>> s)%2^n)=wrd x (h+↑s) n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases v : i<n
  · rw [decide_eq_true v,Bool.true_and,Nat.testBit_shiftRight,
      word_bit _ _ (by omega),word_bit _ _ v,show h+↑(s+i)=h+↑s+↑i by omega]
  rw [decide_eq_false v,Bool.false_and,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt v)))]

def Check.centerAt (e : Check) (a : Int) := a-13-↑e.ticks+↑e.skip

theorem checked (v : Valid p b e) (w : Base x a (p:Int))
    (l : Quiet.Beam x 0 a b r) (z : 386≤r) :
    Band (run x e.ticks) (e.centerAt a) e.phaseAt e.length e.mask := by
  obtain ⟨g,k⟩ := start w l z
  obtain ⟨u,f⟩ := cone g k e.ticks
  obtain ⟨_,q,_,_,_,_,j,d,s⟩ := v
  change Base (run x e.ticks) (a-13-↑e.ticks) (e.anchor p) at u
  change wrd (run x e.ticks) (a-13-↑e.ticks) 400=e.window p b at f
  rw [←f] at d s
  rw [mask _ _ _ _ q] at s
  refine ⟨?_,s⟩
  have c : Base (run x e.ticks) (e.centerAt a) (e.anchor p+↑e.skip) := by
    intro i y
    unfold Check.centerAt at y ⊢
    by_cases o : i<a-13-↑e.ticks
    · rw [u _ o]
      apply congrArg bit
      omega
    let j := (i-(a-13-↑e.ticks)).toNat
    have g : j<e.skip := by unfold j;omega
    have m := congrArg (fun v : Nat => v.testBit j) d
    dsimp only at m
    rw [Nat.testBit_mod_two_pow,decide_eq_true g,Bool.true_and,word_bit _ _ (by omega),
      prefixBit _ (by omega) g,show a-13-↑e.ticks+↑j=i by unfold j;omega] at m
    rw [m]
    apply congrArg bit
    unfold j;omega
  exact c.phase j

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
