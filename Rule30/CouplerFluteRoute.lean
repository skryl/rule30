import Rule30.CouplerFluteLock
import Rule30.CouplerFluteVeto

/-! A 19-cell installation computes a bit at the first return.
A second return uses the generated signal. Each finite check permits
arbitrary later interference through the eastern edge. -/
namespace Rule30.Coupler.Flute
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v : Nat}

def every (d : Nat) (goal : Nat → Bool) : Nat → Nat → Nat → Bool
  | _,0,w => goal w
  | t,k+1,w =>
    let a := driven w (driver.testBit (t%16)) % 2^d
    let b := driven (w+2^d) (driver.testBit (t%16)) % 2^d
    every d goal (t+1) k a && (if a=b then true else every d goal (t+1) k b)

theorem cover (h : Ready x a) {d : Nat} (goal : Nat → Bool)
    (e : every d goal t k (word (run x t) a d)=true) :
    goal (word (run x (t+k)) a d)=true := by
  induction k generalizing t with
  | zero => exact e
  | succ k ih =>
    rw [every] at e
    rw [Bool.and_eq_true] at e
    rw [show t+(k+1)=t+1+k by omega]
    apply ih
    have q := Center.Masks.word_next (run x t) (a-1) d
    rw [show a-1+1=a by omega,power h] at q
    rw [run,q]
    have p : word (run x t) a (d+1)=word (run x t) a d ∨
        word (run x t) a (d+1)=word (run x t) a d+2^d := by
      have m := short (run x t) a (d+1)
      rw [Nat.pow_succ] at m
      have c := crop (run x t) a d
      by_cases u : word (run x t) a (d+1)<2^d
      · rw [Nat.mod_eq_of_lt u] at c;exact Or.inl c
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at c
      exact Or.inr (by omega)
    rcases p with l|l
    · rw [l];exact e.1
    rw [l]
    have v := e.2
    split at v
    · rename_i d;rw [←d];exact e.1
    exact v

def key (u v : Bool) := 0x54c9c+4096*u.toNat+512*(!v).toNat
def Mount (x : Row) (a : Int) (u v : Bool) := Ready x a ∧ word x a 19=key u v

def contacts : Bool → Bool → Nat × Nat × Nat
  | false,true => (0x2bbe,0xabbe,0xabbe)
  | false,false => (0x260e,0x760e,0xf60e)
  | true,true => (0x71dc,0xb1dc,0xf1dc)
  | true,false => (0x63be,0xa3be,0xe3be)

def inbox (u v : Bool) (w : Nat) :=
  let c := contacts u v
  decide (w%65536=c.1 ∨ w%65536=c.2.1 ∨ w%65536=c.2.2)

def immediate (w : Nat) : Bool :=
  decide (level ((w%64)/2)=0) && landing.testBit (w%8192)

def later (w : Nat) : Bool :=
  decide (level ((w%64)/2)=4) && every 16 immediate 0 16 w

def pick (u : Bool) (w : Nat) := if u then immediate w else later w

def checked (u v : Bool) (w : Nat) :=
  pick (!(u && v)) w && (if u then pick v (w ^^^ 2) else true)

set_option maxHeartbeats 4500000 in
theorem routed : ∀u v : Bool,every 19 (inbox u v) 0 16 (key u v)=true := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem arrivals : ∀u v : Bool,
    let c := contacts u v
    checked u v c.1=true ∧ checked u v c.2.1=true ∧ checked u v c.2.2=true :=
  by decide +kernel

end Rule30.Coupler.Flute
