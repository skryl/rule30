import Rule30.BobbinRelayBankFourBoard

/-!
Every port gets a four-state answer on the same row. The answers are
the ordered suffix actions of all admitted commands. Each additional
command creates a new answer and updates every older one.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
open Pulse
set_option Elab.async false

def fold (w : Tape) (i : Nat) : Nat → Op
  | 0 => idOp
  | d+1 => product (w i) (fold w (i+1) d)

def answer (w : Tape) (i n : Nat) := act (fold w i (n+1-i)) (false,false)


def tile (g : Op) : Tile :=
  ⟨size g,mask g,act g,(false,false),⟨Nat.le_trans (by decide) (lengths g).1,(lengths g).2⟩,lookup g⟩

def assemble (w : Tape) : Deck := fun i => tile (w i)
abbrev port (w : Tape) := Deck.port (assemble w)
abbrev program (w : Tape) := Deck.program (assemble w)
abbrev feed (w : Tape) := Deck.feed (assemble w)
abbrev raw (x : Row) (w : Tape) := Deck.raw x (assemble w)
abbrev read (x : Row) (w : Tape) := Deck.read x (assemble w)

theorem agree (w : Tape) (i d : Nat) :
    Deck.scan (assemble w) i d = act (fold w i d) (false,false) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [Deck.advance _ _ _ rfl,ih,fold,compose]
    rfl

theorem finite (w : Tape) {i n N : Nat} (le : i ≤ n) (lt : n < N) :
    read (program w N) w i n = answer w i n :=
  (Deck.finite _ le lt).trans (agree w _ _)

theorem forever (w : Tape) {i n : Nat} (le : i ≤ n) :
    read (feed w) w i n = answer w i n :=
  (Deck.forever _ le).trans (agree w _ _)

theorem append (w : Tape) (i d : Nat) (s : State) :
    act (fold w i (d+1)) s = act (fold w i d) (act (w (i+d)) s) := by
  induction d generalizing i with
  | zero =>
    rw [fold.eq_2 w i,compose]
    simp [fold,act,idOp]
  | succ d ih =>
    rw [fold.eq_2 w i,fold.eq_2 w i,compose,compose,ih (i+1),show i+1+d=i+(d+1) by omega]

theorem origin (w : Tape) (i n : Nat) :
    answer w i n = ((fold w i (n+1-i)).1,(fold w i (n+1-i)).2.1) := by
  simp [answer,act]

theorem updated (w : Tape) (x : Row) {i n : Nat} (le : i ≤ n)
    (old : read x w i n=answer w i n)
    (fresh : read x w i (n+1)=answer w i (n+1))
    (newest : read x w (n+1) (n+1)=answer w (n+1) (n+1)) :
    let a := read x w i n
    let u := read x w (n+1) (n+1)
    let gate := (fold w i (n+1-i)).2.2
    read x w i (n+1) = (a.1 ^^ u.1,a.2 ^^ u.2 ^^ (gate && u.1)) := by
  dsimp only
  rw [old,fresh,newest,origin w i n,answer,answer,show n+1+1-(n+1)=1 by omega,
    show n+1+1-i=n+1-i+1 by omega,append,show i+(n+1-i)=n+1 by omega,
    fold.eq_2 w (n+1),fold.eq_1 w (n+1+1),compose]
  simp [act,idOp,Bool.xor_comm]

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
