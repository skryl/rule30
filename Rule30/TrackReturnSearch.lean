import Rule30.TrackReturnFamily

/-! A bisection uses the clock and width only. The sampled
waveform need not be monotone. Antiperiod supplies opposite endpoints. -/
namespace Rule30.TrackReturn
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)


def bisect (f : Nat → Bool) : Nat → Nat → Nat
  | 0,a => a
  | j+1,a => if f (a+2^j) then bisect f j a else bisect f j (a+2^j)

theorem finds (f : Nat → Bool) (j a : Nat) (x : f a=false) (y : f (a+2^j)=true) :
    let m := bisect f j a
    a≤m ∧ m<a+2^j ∧ f m=false ∧ f (m+1)=true := by
  induction j generalizing a with
  | zero =>
    rw [bisect];exact ⟨Nat.le_refl _,Nat.lt_succ_self _,x,y⟩
  | succ j ih =>
    rw [bisect]
    have b : a+2^(j+1)=a+2^j+2^j := by rw [Nat.pow_succ];omega
    cases e : f (a+2^j)
    · rw [b] at y
      have v := ih _ e y
      exact ⟨by simp only [Bool.false_eq_true,↓reduceIte];omega,
        by simp only [Bool.false_eq_true,↓reduceIte];omega,v.2.2⟩
    have v := ih a x e
    exact ⟨v.1,by simp only [↓reduceIte];omega,v.2.2⟩

def origin := Landing.base table

theorem period : origin.P=2^96 := by
  have d := Queue.Flare.Focus.power (Queue.Fast.raw table)
  exact d

def shift (h : Nat) :=
  if origin.row 1 (origin.tap (pin h)) then 1+2^pin h else 1

theorem shifted (h : Nat) :
    origin.row (shift h) (origin.tap (pin h))=false := by
  have p := origin.stride 1 (pin h) 1
  rw [Nat.mul_one] at p
  rw [shift]
  cases e : origin.row 1 (origin.tap (pin h))
  · exact e
  rw [if_pos rfl,p,e]
  decide

def trial (h i : Nat) :=
  origin.row (shift h+i*jump h) (origin.tap (pin h))

theorem zero (h : Nat) : origin.x (origin.tap (pin h))=false :=
  TrackSync.dark (Queue.Fast.raw table) _ (by unfold pin;have := TrackSync.large h;omega)

theorem endpoints (h : Nat) : trial h 0=false ∧ trial h (2^depth h)=true := by
  have f := origin.stride (shift h) (pin h) 7
  rw [shifted] at f
  rw [trial,trial,Nat.zero_mul,Nat.add_zero,shifted,span,f]
  decide

def test (h : Nat) := bisect (trial h) (depth h) 0
def offset (h : Nat) := shift h+test h*jump h

theorem ready (h : Nat) :
    offset h<shift h+2^pin h*7 ∧
    origin.row (offset h) (origin.tap (pin h))=false ∧
    origin.row (offset h+jump h) (origin.tap (pin h))=true := by
  have p := finds (trial h) (depth h) 0 (endpoints h).1
    (by rw [Nat.zero_add];exact (endpoints h).2)
  have l : test h<2^depth h := by rw [←Nat.zero_add (2^depth h)];exact p.2.1
  have b : 0<jump h := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  rw [←span,offset]
  refine ⟨Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right l b) _,p.2.2.1,?_⟩
  rw [Nat.add_assoc,←Nat.succ_mul]
  exact p.2.2.2

end Rule30.TrackReturn
