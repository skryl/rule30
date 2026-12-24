import Rule30.Basic

/-! Autonomous finite words. Apply Rule 30 with a virtual high on the
west and two blanks on the east. Remove the entire leading run of 01
pairs. Although the length can rise or fall, this map is injective
on words with no such leading pair. -/

namespace Rule30.WriteChain.Strip

set_option maxHeartbeats 5000000

abbrev Word := List Bool

def atBit : Word → Nat → Bool
  | [],_ => false
  | a::_,0 => a
  | _::w,j+1 => atBit w j

def raw (u : Bool) : Word → Word
  | [] => [u]
  | x::w => localRule u x (atBit w 0) :: raw x w

def pad : Nat → Word → Word
  | 0,w => w
  | n+1,w => false :: true :: pad n w

def cut : Word → Nat × Word
  | false::true::w => let v := cut w; (v.1+1,v.2)
  | w => (0,w)

def trim (w : Word) := (cut w).2

def normal (w : Word) := trim w=w

def skip (w : Word) := (cut (raw true w)).1

def tick (w : Word) := trim (raw true w)

def evolve (w : Word) : Nat → Word
  | 0 => w
  | t+1 => tick (evolve w t)

def place (w : Word) : Nat → Nat
  | 0 => 0
  | t+1 => place w t + skip (evolve w t)

theorem rawSize (a : Bool) (w : Word) : (raw a w).length=w.length+1 := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => rw [raw,List.length_cons,ih,List.length_cons]

theorem padSize (w : Word) (n : Nat) : (pad n w).length=w.length+2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,List.length_cons,List.length_cons,ih];omega

theorem join (w : Word) : pad (cut w).1 (trim w)=w := by
  induction w using cut.induct with
  | case1 w ih => exact congrArg (fun x => false::true::x) ih
  | case2 w h => rw [trim,cut.eq_2 _ h];rfl

theorem clean (w : Word) : normal (trim w) := by
  induction w using cut.induct with
  | case1 w ih => exact ih
  | case2 w h => unfold normal trim;simp only [cut.eq_2 _ h]

theorem unpad (n : Nat) (w : Word) : trim (pad n w)=trim w := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem across (n : Nat) (w : Word) : raw true (pad n w)=pad n (raw true w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pad,raw,raw,ih]
    rfl

theorem invert {u v : Bool} {w y : Word} (e : raw u w=raw v y) : u=v ∧ w=y := by
  have l : w.length=y.length := by
    have z := congrArg List.length e
    rw [rawSize,rawSize] at z
    omega
  induction w generalizing u v y with
  | nil =>
    cases y with
    | nil => exact ⟨(List.cons.inj e).1,rfl⟩
    | cons => simp at l
  | cons b w ih =>
    cases y with
    | nil => simp at l
    | cons c y =>
      obtain ⟨a,r⟩ := List.cons.inj e
      obtain ⟨rfl,rfl⟩ := ih r (by simpa using l)
      rw [localRule,localRule,Bool.xor_left_inj] at a
      exact ⟨a,rfl⟩

theorem padAdd (m n : Nat) (w : Word) : pad n (pad m w)=pad (m+n) w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,ih,←Nat.add_assoc,pad]

theorem injective {w y : Word} (a : normal w) (b : normal y) (e : tick w=tick y) : w=y := by
  have h : raw true w=pad (skip w) (tick w) := (join _).symm
  have g : raw true y=pad (skip y) (tick y) := (join _).symm
  have c : raw true (pad (skip y) w)=raw true (pad (skip w) y) := by
    rw [across,across,h,g,e,padAdd,padAdd,Nat.add_comm]
  have z := congrArg trim (invert c).2
  rwa [unpad,unpad,a,b] at z

theorem width (w : Word) (t : Nat) :
    (evolve w t).length + 2*place w t=w.length+t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have eq : pad (skip (evolve w t)) (evolve w (t+1))=raw true (evolve w t) := join _
    have l := congrArg List.length eq
    rw [padSize,rawSize] at l
    rw [place]
    omega

end Rule30.WriteChain.Strip
