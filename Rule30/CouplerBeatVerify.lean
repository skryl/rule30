import Rule30.CouplerBeatTree

/-! Soundness for arbitrary rows of a checked adaptive certificate. -/
namespace Rule30.Coupler.Beat.Wake
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {p r v n t f : Nat}

variable {c : Map} {u w : Nat}

theorem allowed (e : accept v w r=true) (l : u≤w) : Valid v u ((r:Int)-1) := by
  unfold accept at e
  unfold Valid
  by_cases p : v<1024
  · rw [if_pos p,decide_eq_true_eq] at e
    rw [if_pos p];omega
  rw [if_neg p,decide_eq_true_eq] at e
  rw [if_neg p];omega

theorem scanned (g : Spot y (a+10) j) (l : i-1+(r:Int)≤j)
    (e : scan c v (phase a i) n r (word y (i-1+(r:Int)) n)=true) :
    Valid v (grade c y (a+10) j) (j-i) := by
  induction n generalizing r with
  | zero => simp [scan] at e
  | succ n ih =>
    rw [scan] at e
    rw [word_bit _ _ (by omega),Int.natCast_zero,Int.add_zero,tail,←phaseNext] at e
    have b : pattern.testBit (phase (a+10) (i-1+(r:Int)))=bit (a+10+(i-1+(r:Int))) := rfl
    rw [b] at e
    split at e
    · rename_i d
      have q : i-1+(r:Int)≠j := by
        intro h
        rw [h] at d
        exact g.2 d
      rw [show i-1+↑r+1=i-1+↑(r+1:Nat) by omega] at e
      exact ih (by omega) e
    rename_i d
    have q : i-1+(r:Int)=j := by
      by_cases z : i-1+(r:Int)<j
      · exact False.elim (d (g.1 _ z))
      omega
    rw [q] at e
    rw [show j-i=(r:Int)-1 by omega]
    exact allowed e (cap _ _ _ _)

theorem inspected (h : Spot x a i) (g : Spot (step x) (a+10) j)
    (e : inspect c v (phase a i) f t (word x (i+1) t)=true) :
    Valid v (grade c (step x) (a+10) j) (j-i) := by
  induction f generalizing t with
  | zero => simp [inspect] at e
  | succ f ih =>
    rw [inspect] at e
    split at e
    · rename_i d
      rw [projection h] at d
      apply scanned (i:=i) (r:=0) g (by have := spotBound h g;omega)
      simpa only [Int.natCast_zero,Int.add_zero] using d
    rw [Bool.and_eq_true] at e
    apply ih (t:=t+1)
    rw [extend]
    split
    · exact e.2
    exact e.1

theorem certified (h : Spot x a i) (g : Spot (step x) (a+10) j) (z : Tree)
    (e : certify c (phase a i) z t (word x (i+1) t)=true) :
    Valid (value z x (i+1+t)) (grade c (step x) (a+10) j) (j-i) := by
  induction z generalizing t with
  | leaf v => exact inspected h g e
  | fork z o l r =>
    rw [certify,Bool.and_eq_true] at e
    rw [value,show i+1+↑t+1=i+1+↑(t+1:Nat) by omega]
    split
    · rename_i d
      apply r
      rw [extend,if_pos d]
      exact e.2
    rename_i d
    apply l
    rw [extend,if_neg d]
    exact e.1

theorem advances (ok : ∀p : Fin 80,passed c p.val=true)
    (h : Spot x a i) (g : Spot (step x) (a+10) j) :
    Valid (grade c x a i) (grade c (step x) (a+10) j) (j-i) := by
  have s := ok ⟨phase a i,phaseBound ..⟩
  dsimp only [passed] at s
  rw [Bool.and_eq_true] at s
  have q := certified (c:=c) (t:=0) h g (c (phase a i)) s.2
  simpa only [Int.natCast_zero,Int.add_zero,grade] using q

theorem bounded (ok : ∀p : Fin 80,passed c p.val=true) (x : Row) (a i : Int) :
    grade c x a i≤1065 := by
  have s := ok ⟨phase a i,phaseBound ..⟩
  dsimp only [passed] at s
  rw [Bool.and_eq_true,decide_eq_true_eq] at s
  exact Nat.le_trans (upperCode _ _ _) s.1

end Rule30.Coupler.Beat.Wake
