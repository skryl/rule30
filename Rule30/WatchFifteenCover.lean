import Rule30.WatchFifteenBlock

/-!
A cover is a union of sets of words with specified low bits. Its low
six bits count the entries. Each subsequent 64-bit entry encodes
the prefix length n in six bits, then the low n payload bits.

A five-bit witness is either zero, requesting a split on the next
unknown bit, or one plus the index of a verified destination.
Neither the proposed prefixes nor the witnesses need to be trusted.
-/
namespace Rule30.Watched.Control.Fifteen.Cover

open Store

def count (u : Nat) := u%64
def entry (u i : Nat) := (u >>> (6+64*i))%2^64
def width (u i : Nat) := entry u i%64
def word (u i : Nat) := entry u i/64
def has (u x : Nat) := ∃ i, i<count u ∧ x%2^(width u i)=word u i

def walk (c : Bool) (v : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0,_,_,_ => none
  | n+1,k,y,w =>
    let i := w%32
    if i=0 then
      match walk c v n (k+1) y (w/32) with
      | none => none
      | some w' => walk c v n (k+1) (y+2^k) w'
    else if i≤count v && width v (i-1)<k &&
        (c || !y.testBit 0) && tick c y%2^(width v (i-1))==word v (i-1)
      then some (w/32)
      else none

variable {x y k u v w r n : Nat} {c : Bool}

theorem walked (m : x%2^k=y) (a : walk c v n k y w=some r) :
    (c || !x.testBit 0)=true ∧ has v (tick c x) := by
  induction n generalizing k y w r with
  | zero => contradiction
  | succ n ih =>
    simp only [walk] at a
    split at a
    · cases e : walk c v n (k+1) y (w/32) with
      | none => rw [e] at a;contradiction
      | some w' =>
        rw [e] at a
        have b := Nat.mod_add_div (x%(2^k*2)) (2^k)
        rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,m,←Nat.pow_succ] at b
        rcases (show x/2^k%2=0 ∨ x/2^k%2=1 by omega) with h|h
        · rw [h,Nat.mul_zero,Nat.add_zero] at b
          exact ih b.symm e
        rw [h,Nat.mul_one] at b
        exact ih b.symm a
    rename_i z
    split at a
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      have p : Match x y k := Match.same m
      have b := h.1.1.2
      have d : Match x y (width v (w%32-1)+1) := p.restrict b
      exact ⟨by rw [p 0 (by omega)];exact h.1.2,
        _,show w%32-1<count v by omega,(d.tick c).clip.trans h.2⟩
    contradiction

def start (p : Bool) (x : Nat) := if p then block x else x
def span (p : Bool) (n : Nat) := if p then n+15 else n

theorem match_start (p : Bool) (m : x%2^k=y) :
    start p x%2^(span p k)=start p y := by
  cases p
  · exact m
  change block x%2^(k+15)=block y
  have a := Nat.mod_add_div x (2^k)
  rw [m] at a
  have b := Nat.mod_lt x (Nat.two_pow_pos k)
  rw [m] at b
  rw [block,block,Nat.pow_add,Nat.mul_comm (2^k)]
  have d : 16332+32768*x=16332+32768*y+2^15*2^k*(x/2^k) := by
    rw [Nat.mul_assoc (2^15)]
    omega
  rw [d,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

def packet (c p : Bool) (u v : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,w =>
    match walk c v 12 (span p (width u n)) (start p (word u n)) w with
    | none => false
    | some z => packet c p u v n z

theorem checked {p : Bool} {i : Nat} (h : i<n) (m : x%2^(width u i)=word u i)
    (a : packet c p u v n w=true) :
    (c || !(start p x).testBit 0)=true ∧ has v (tick c (start p x)) := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    rw [packet] at a
    cases e : walk c v 12 (span p (width u n)) (start p (word u n)) w with
    | none => rw [e] at a;contradiction
    | some z =>
      rw [e] at a
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with b|b
      · exact ih b a
      subst i
      exact walked (match_start p m) e

def check (v : Nat) : Bool → Nat → List Bool → List (Nat × Nat) → Bool
  | false,u,[],[] => u==v
  | _,_,[],_ => false
  | _,_,_::_,[] => false
  | p,u,c::cs,(a,w)::ws => packet c p u a (count u) w && check v false a cs ws

theorem sound {p : Bool} {cs : List Bool} {ws : List (Nat × Nat)} (h : has u x)
    (a : check v p u cs ws=true) :
    Twelve.allowed cs (start p x)=true ∧ has v (feed cs (start p x)) := by
  induction cs generalizing p u x ws with
  | nil =>
    cases p <;> cases ws <;> simp only [check,Bool.false_eq_true,beq_iff_eq] at a
    · subst u; exact ⟨rfl,h⟩
    all_goals contradiction
  | cons c cs ih =>
    cases ws with
    | nil => rw [check] at a;contradiction
    | cons z ws =>
      obtain ⟨z,w⟩ := z
      rw [check,Bool.and_eq_true] at a
      obtain ⟨i,l,m⟩ := h
      obtain ⟨g,b⟩ := checked l m a.1
      rw [Twelve.allowed,g,Bool.true_and,feed]
      exact ih b a.2

end Rule30.Watched.Control.Fifteen.Cover
