import Rule30.FlareFirstWave

/-! A 44-bit cone moving one site west per tick. The unknown suffix never
enters it. At the tested time it either contains an advancing wave or an
armed contact at the very same position. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
open Center (word_bit)
open Center.Reverse (word short crop)

def chase (p : Int) (w : Nat) : Nat → Nat
  | 0 => w
  | r+1 => pass 44 (p+38*↑r) true (chase p w r)

variable {x : Row} {a p : Int} {w r n : Nat}

theorem cone (h : Base x a p) (v : word x a 44=w) (r : Nat) :
    Base (run x r) (a-r) (p+38*↑r) ∧
    word (run x r) (a-r) 44=chase p w r := by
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
    have v' := Center.Masks.word_next u (j-2) 44
    rw [show j-2+1=j-1 by omega,b,show word u (j-1) (44+1) = (u (j-1)).toNat + 2 * word u (j-1+1) 44 by rfl,c,Int.sub_add_cancel] at v'
    rw [chase,pass,if_pos rfl,←ih.2,Nat.mod_eq_of_lt (short ..)]
    exact v'

def seek (fire : Bool) (p : Int) (w : Nat) : Nat → Bool
  | 0 => decide (p%143=47) &&
      (if fire then (flight 0).testBit (w%32) else decide (w%16=8))
  | n+1 => decide (w%2=(bit p).toNat) && seek fire (p+1) (w/2) n

def Received (x : Row) (a : Int) (fire : Bool) : Prop :=
  if fire then Wave x a 0 else Armed x a

private theorem low (x : Row) (a : Int) {m k : Nat} (h : m≤k) :
    word x a k % 2^m=word x a m := by
  induction h with
  | refl => exact Nat.mod_eq_of_lt (short ..)
  | step h ih => rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h),crop,ih]

theorem locate {fire : Bool} {k : Nat} (l : n+5≤k) (h : Base x a p)
    (e : seek fire p (word x a k) n=true) : Received x (a+n) fire := by
  induction n generalizing k a p with
  | zero =>
    rw [seek,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [Int.natCast_zero,Int.add_zero]
    have b : Base x a 47 := h.phase e.1
    cases fire
    · have u : word x a k % 2^4 = 8 := of_decide_eq_true e.2
      rw [low x a (by omega)] at u
      exact ⟨b,u⟩
    · have u : (flight 0).testBit (word x a k % 2^5)=true := e.2
      rw [low x a (by omega)] at u
      have z : Band x a 47 5 (flight 0) := ⟨b,u⟩
      unfold Received Wave center
      simpa only [if_pos rfl,Nat.zero_div,Int.natCast_zero,Int.sub_zero] using z
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [seek,Bool.and_eq_true,decide_eq_true_eq,Center.Reverse.head,Center.Reverse.tail] at e
      have b : Base x (a+1) (p+1) := by
        intro i hi
        by_cases c : i<a
        · rw [h _ c,show p+1+(i-(a+1))=p+(i-a) by omega]
        rw [show p+1+(i-(a+1))=p by omega,show i=a by omega]
        have u := e.1
        cases f : x a <;> cases g : bit p <;> simp_all
      rw [show a+↑(n+1)=a+1+n by omega]
      exact ih (by omega) b e.2

theorem terminal {fire : Bool} (h : Base x a p) (v : word x a 44=w)
    (l : n≤39) (e : seek fire (p+38*↑r) (chase p w r) n=true) :
    Received (run x r) (a-r+n) fire := by
  obtain ⟨b,d⟩ := cone h v r
  rw [←d] at e
  exact locate (by omega) b e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
