import Rule30.FlareTrackBeat

/-! A fixed lag between two global highs suffices at the compressed sweep rate. The second high occurs before the tape empties. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Beat
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false
variable {α : Type} {P u v : Word} {k h j t i : Nat} {a : Alphabet α}
  {c : Controller α} {w : List α}

/-- A virtual high precedes the first sweep. Every later value is
the actual global phase bit of one two-generation sweep. -/
def signal (P u : Word) : Nat → Bool
  | 0 => true
  | t+1 => ((machine P).state (false,u) t).1

def hit (P u : Word) (h t : Nat) :=
  signal P u t=true ∧ signal P u (t+(h+2))=true

theorem low (P : Word) (l : u.length%2^(k+2)=2^k) (z : 0<t) (b : t<k+2) :
    signal P u t=false := by
  cases t with
  | zero => omega
  | succ t => exact zeroPhase P l (by omega)

theorem high (P : Word) (l : u.length%2^(k+2)=2^k) : signal P u (k+2)=true :=
  onePhase P l

theorem delay (P : Word) (l : u.length%2^(k+2)=2^k) (t : Nat) :
    signal P u (k+2+t)=signal P (Select P u k) t := by
  cases t with
  | zero => exact high P l
  | succ t => rw [Nat.add_succ,signal,Machine.advance,selected _ _ _ l,signal]

theorem localHit (P : Word) (l : u.length%2^(k+2)=2^k) : hit P u k 0 :=
  ⟨rfl,by rw [Nat.zero_add];exact high P l⟩

theorem before (l : u.length%2^(k+2)=2^k) (g : h<k) (e : hit P u h i) :
    k+2≤i := by
  by_cases z : i=0
  · subst i
    exact False.elim (Bool.false_ne_true ((low P l (t:=0+(h+2)) (by omega) (by omega)).symm.trans e.2))
  exact Nat.le_of_not_lt fun q =>
    Bool.false_ne_true ((low P l (by omega) q).symm.trans e.1)

theorem later (P : Word) (l : u.length%2^(k+2)=2^k) (h t : Nat) :
    hit P u h (k+2+t) ↔ hit P (Select P u k) h t := by
  rw [hit,hit,delay _ l,Nat.add_assoc,delay _ l]

/-- The second high still occurs with data left to consume. -/
def early (P u : Word) (h t : Nat) :=
  hit P u h t ∧ ((machine P).state (false,u) (t+(h+1))).2≠[]

theorem firstEarly (P : Word) (l : u.length%2^(k+2)=2^k) : early P u k 0 :=
  ⟨localHit P l,by rw [Nat.zero_add];exact oneNonempty P l⟩

theorem onward (P : Word) (l : u.length%2^(k+2)=2^k) (h t : Nat) :
    early P u h (k+2+t) ↔ early P (Select P u k) h t := by
  rw [early,early,later _ l,Nat.add_assoc,Machine.advance,selected _ _ _ l]

end Rule30.DoubleRelay.Bobbin.Track.Beat
