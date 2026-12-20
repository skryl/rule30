import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrio

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two independent checks at a junction. In each half, four
input trits suffice to forget the earlier context.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

def cert (u v : Trace) (l bits : Nat) : Bool :=
  decide (4≤u.length) && examine l bits [] u v

theorem cert_ok {bits : Nat} (hn : 2≤n) (a : Mark x n u)
    (g : Window x n (l+2) bits.testBit) (q : cert u v l bits=true) :
    Mark x (n+(l+2)) v := by
  rw [cert,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨d,e⟩ := q
  rw [past_irrelevant d _ _ _ (trace x n 4)] at e
  exact ⟨examine_ok hn g rfl a.future e⟩

def review (u t v : Trace) (d : Bool) (j l k : Nat) :=
  cert u t j (Write.code d) &&
  cert t ((stack k).reverse++v) l (Write.code d/2^(j+2))

theorem double {d : Bool} {t : Trace} (a : j+2+(l+2)=34)
    (q : review u t v d j l k=true) : Panel u v (Write.load d) 34 k := by
  apply junction
  intro x n hn h p
  rw [review,Bool.and_eq_true] at q
  have w : Window x n (j+2) (Write.code d).testBit := fun i f => p _ (by omega)
  have y : Window x (n+(j+2)) (l+2) (Write.code d/2^(j+2)).testBit := by
    intro i hi
    rw [Nat.add_assoc,p _ (by omega),Nat.testBit_div_two_pow,Nat.add_comm (j+2)]
  have g := cert_ok (by omega) (cert_ok hn h w q.1) y q.2
  rw [Nat.add_assoc,a] at g
  exact g

abbrev Mode := Fin 3

def token : Mode → Trace
  | 0 => label (false,false)
  | 1 => label (false,true)
  | _ => label (true,false)

def change : Bool → Mode → Mode
  | false,0 => 2
  | false,1 => 0
  | false,_ => 1
  | true,0 => 1
  | true,1 => 0
  | true,_ => 2

def suffix (s : Tape) := prefixTape (parse "101")
  (Write.load true (prefixTape (parse "100000") s))

def load (b : Bool) (s : Tape) := Write.load (!b) (suffix s)

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
