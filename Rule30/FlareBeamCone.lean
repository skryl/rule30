import Rule30.FlareBeamSignal

/-! Track a 400-site cone moving west, for arbitrary eastern continuations of a long blank prefix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option exponentiation.threshold 1024
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

variable {p : Int} {w : Nat}

def chase (p : Int) (w : Nat) : Nat → Nat
  | 0 => w
  | r+1 => pass 400 (p+38*↑r) true (chase p w r)


theorem cone (h : Base x a p) (v : wrd x a 400=w) (r : Nat) :
    Base (run x r) (a-r) (p+38*↑r) ∧
    wrd (run x r) (a-r) 400=chase p w r := by
  induction r with
  | zero => simpa only [run,Int.natCast_zero,Int.mul_zero,Int.sub_zero,
      Int.add_zero,chase] using And.intro h v
  | succ r ih =>
    let u := run x r
    let j := a-r
    let q := p+38*↑r
    have e : a-↑(r+1)=j-1 := by unfold j;omega
    have c : u (j-1) = bit (q-1) := by
      rw [show u (j-1)=bit (q+(j-1-j)) from ih.1 _ (by unfold j;omega),
        show q+(j-1-j)=q-1 by omega]
    have b : u (j-2) = bit (q-2) := by
      rw [show u (j-2)=bit (q+(j-2-j)) from ih.1 _ (by unfold j;omega),
        show q+(j-2-j)=q-2 by omega]
    rw [run,e]
    constructor
    · rw [show p+38*↑(r+1)=q+39-1 by unfold q;omega]
      exact ih.1.next (d:=true) (.inl rfl)
    have v' := Center.Masks.word_next u (j-2) 400
    rw [show j-2+1=j-1 by omega,b,show wrd u (j-1) (400+1) = (u (j-1)).toNat + 2 * wrd u (j-1+1) 400 by rfl,c,Int.sub_add_cancel] at v'
    rw [chase,pass,if_pos rfl,←ih.2,Nat.mod_eq_of_lt (short ..)]
    exact v'


def wall := pattern + 2^143*(pattern + 2^143*(pattern + 2^143*pattern))
def prefixAt (p : Int) (n : Nat) := (wall >>> (p%143).toNat)%2^n

set_option maxHeartbeats 1600000 in
private theorem layout : ∀i : Fin 572,wall.testBit i.val=bit i.val := by decide +kernel

theorem prefixBit (p : Int) (z : n≤400) (l : i<n) :
    (prefixAt p n).testBit i=bit (p+↑i) := by
  rw [prefixAt,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight]
  have e := layout ⟨(p%143).toNat+i,by omega⟩
  dsimp only at e
  rw [e]
  exact same (by omega)

def loaded (p : Int) (b : Bool) := prefixAt (p-13) 13 ||| (b.toNat <<< 13)

theorem start (w : Base x a p) (h : Quiet.Beam x 0 a b r) (z : 386≤r) :
    Base x (a-13) (p-13) ∧ wrd x (a-13) 400=loaded p b := by
  refine ⟨fun i l => ?_,?_⟩
  · rw [w _ (by omega),show p-13+(i-(a-13))=p+(i-a) by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<400
  · rw [word_bit _ _ l,loaded,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases u : i<13
    · rw [prefixBit _ (by decide) u,decide_eq_false (by omega),Bool.false_and,Bool.or_false,
        w _ (by omega),show p+(a-13+↑i-a)=p-13+↑i by omega]
    rw [prefixAt,Nat.testBit_mod_two_pow,decide_eq_false u,Bool.false_and,Bool.false_or,
      decide_eq_true (by omega),Bool.true_and]
    by_cases e : i=13
    · have q : x a=b := h.1
      rw [e,show a-13+↑(13:Nat)=a by omega,q]
      cases b <;> decide
    have q : x (a-13+↑i)=false := h.2 _ (by omega) (by omega)
    rw [q]
    exact (Nat.testBit_lt_two_pow (by have := Nat.two_pow_pos (i-13);cases b <;> simp <;> omega)).symm
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt l)))]
  rw [loaded,Nat.testBit_or,prefixAt,Nat.testBit_mod_two_pow,decide_eq_false (by omega),
    Bool.false_and,Bool.false_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and]
  exact (Nat.testBit_lt_two_pow (by have := Nat.two_pow_pos (i-13);cases b <;> simp <;> omega)).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
