import Rule30.ForwardWeaveSlot

/-!
A data relay puts its pending bit at the end of a stream in broad slots.
It uses only the change of a binary message, a one-bit register and the
previous blank test. Identical slots can be read any positive number of
times without appending twice.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)


structure Field where
  shade : Bool
  digit : Digit

def seed (x : Nat → Bool) (n : Nat) : Field := ⟨x n,none⟩

def wideStream (h : Nat) (u : Word) (s : Nat) : Field :=
  ⟨broad h s,stream u (interval h s)⟩

def memory (a : Word) (x : Nat → Field) : Nat → Register a
  | 0 => count _ 0
  | n+1 => if (x n).shade=(x (n+1)).shade then memory a x n
    else advance a (memory a x n) (x n).digit

def put (b : Digit) (x : Nat → Field) (n : Nat) : Field :=
  ⟨(x n).shade,write b.toList (memory b.toList x n) (x n).digit⟩

variable {p : Program} {w u : Word} {c : Post p w} {h : Nat} {x : Nat → Field}

theorem memorized (g : c.Fits h) (e : ∀ n, x n=wideStream h u (c.time n))
    (a : Word) (n : Nat) : memory a x n=prior a u (interval h (c.time n)) := by
  induction n with
  | zero =>
    rw [memory,g.start]
    simp [prior]
  | succ n ih =>
    rw [memory,ih,e n,e (n+1)]
    simp only [wideStream,broad]
    rcases g.change n with v|v
    · rw [v,if_pos rfl]
    rw [v,if_neg (by rw [odd,odd,decide_eq_decide];omega)]
    exact (append a u _).1

theorem filled (g : c.Fits h) (e : ∀ n, x n=wideStream h u (c.time n))
    (b : Digit) (n : Nat) : put b x n=wideStream h (u++b.toList) (c.time n) := by
  rw [put,memorized g e,e]
  simp only [wideStream,(append b.toList u _).2]

theorem initiated {y : Nat → Bool} (e : ∀ n, y n=broad h (c.time n)) (n : Nat) :
    seed y n=wideStream h [] (c.time n) := by
  rw [seed,e]
  rfl

/-- A pure power contact samples the broad field at every slot, regardless
of the unknown initial age. -/
theorem pure (g : Begin p w c.rank (c.time 0)) (n : Nat) :
    interval (2^c.rank) (c.time n)=n := by
  have e := g.index
  have a := g.positive
  have h : c.time 0-1<2^c.rank := by omega
  rw [interval,c.date,show c.time 0+2^c.rank*n-1=c.time 0-1+2^c.rank*n by omega,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt h,Nat.zero_add]

end Rule30.ForwardWeave
