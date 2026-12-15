import Rule30.ForwardWave

/-!
A sequence of trits represents an arbitrary finite tape. Alternating
positions carry the head and the entire tail. Each end trit advances a
finite appendant register. It does not store the old tape or its length.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)

abbrev Digit := Option Bool

/-- Zero-based positions, so the letter index is the valuation of n+1. -/
def stream : Word → Nat → Digit
  | [],_ => none
  | b::u,n => if n%2=0 then some b else stream u (n/2)

def width (u : Word) := 2^u.length

theorem positive (u : Word) : 0<width u := Nat.two_pow_pos _

theorem wide (b : Bool) (u : Word) : width (b::u)=2*width u := by
  rw [width,List.length_cons,Nat.pow_succ'];rfl

theorem begin (u : Word) : stream u 0=u.head? := by cases u <;> simp [stream]

theorem head (b : Bool) (u : Word) (n : Nat) : stream (b::u) (2*n)=some b := by
  rw [stream,if_pos (by omega)]

theorem tail (b : Bool) (u : Word) (n : Nat) : stream (b::u) (2*n+1)=stream u n := by
  rw [stream,if_neg (by omega),show (2*n+1)/2=n by omega]

theorem repeats (u : Word) (n d : Nat) :
    stream u (n+width u*d)=stream u n := by
  induction u generalizing n with
  | nil => rfl
  | cons b u ih =>
    rw [wide,Nat.mul_assoc,stream,stream,show (n+2*(width u*d))%2=n%2 by omega,
      show (n+2*(width u*d))/2=n/2+width u*d by omega,ih]

theorem cyclic (u : Word) (n : Nat) : stream u (n%width u)=stream u n := by
  have v := repeats u (n%width u) (n/width u)
  rw [Nat.mod_add_div] at v
  exact v.symm

theorem splice (u v : Word) (n : Nat) :
    stream (u++v) n=(stream u n).or (stream v (n/width u)) := by
  induction u generalizing n with
  | nil => simp [stream,width]
  | cons b u ih =>
    rw [List.cons_append,stream,stream,wide,←Nat.div_div_eq_div_mul,ih]
    split <;> rfl

theorem blank (u : Word) (n : Nat) : stream u n=none ↔ width u ∣ n+1 := by
  induction u generalizing n with
  | nil => simp [stream,width]
  | cons b u ih =>
    rw [stream,wide]
    split
    · constructor
      · intro z;contradiction
      intro y
      have := Nat.dvd_trans (Nat.dvd_mul_right 2 _) y
      omega
    rw [ih,show n+1=2*(n/2+1) by omega]
    exact ⟨Nat.mul_dvd_mul_left 2,Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)⟩

abbrev Register (a : Word) := Fin (width a)

def count (a : Word) (n : Nat) : Register a := ⟨n%width a,Nat.mod_lt _ (positive _)⟩

def advance (a : Word) (r : Register a) (d : Digit) : Register a :=
  if d=none then count a (r.val+1) else r

def write (a : Word) (r : Register a) (d : Digit) : Digit :=
  d.or (stream a r.val)

def prior (a u : Word) (n : Nat) := count a (n/width u)

/-- One finite-state step, at a single position of an arbitrary tape.
The quantities n and u are absent from both transition functions. -/
theorem append (a u : Word) (n : Nat) :
    advance a (prior a u n) (stream u n)=prior a u (n+1) ∧
    write a (prior a u n) (stream u n)=stream (u++a) n := by
  constructor
  · simp only [advance,blank]
    split
    · rename_i h
      rw [prior,prior,Nat.succ_div_of_dvd h]
      apply Fin.ext
      simp [count,Nat.mod_add_mod]
    rw [prior,prior,Nat.succ_div_of_not_dvd (by assumption)]
  rw [splice,write]
  simp only [prior,count,cyclic]

theorem empty (d : Digit) : write [] (count [] 0) d=d := by cases d <;> rfl

theorem recovers (u v : Word) (h : ∀ i, stream u i=stream v i) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons =>
      have := h 0
      simp [stream] at this
  | cons b u ih =>
    cases v with
    | nil =>
      have := h 0
      simp [stream] at this
    | cons d v =>
      have e := h 0
      simp [stream] at e
      rw [e,ih v (fun i => by simpa only [tail] using h (2*i+1))]

end Rule30.ForwardWeave
