import Rule30.TrackSpoolQuotientFieldClock

/-!
A command on two consecutive raw cells. The eastern bit x and the
western bit y obey x' = x XOR (r OR s), y' = y XOR (x OR r), where
r,s are their next two eastern cells. An arbitrary interval thus acts
by x' = x XOR a, y' = y XOR b XOR (c AND x).
The verifier checks 2388 LSB-first addresses in parallel.
-/
namespace Rule30.TrackSpool.Quotient.Field.Window
open Plan.Packed (ones ones_bit)

abbrev full := ones 2388

/-- One bit plane per time digit, starting with its low bit. -/
def number : List Nat → Nat → Nat
  | [], _ => 0
  | b::w, i => (b.testBit i).toNat+2*number w i

def compareAt : List Nat → Nat → Nat → Nat
  | [], t, a => if t=0 then a else full
  | b::w, t, a =>
    compareAt w (t/2) (if t%2=0 then a &&& (full ^^^ b) else a ||| (full ^^^ b))

def below (w : List Nat) (t : Nat) := compareAt w t 0

theorem compare_ok (w : List Nat) (i : Nat) (l : i<2388) (t a : Nat) :
    (compareAt w t a).testBit i=true ↔
      number w i<t ∨ number w i=t ∧ a.testBit i=true := by
  induction w generalizing t a with
  | nil =>
    by_cases e : t=0 <;> simp [compareAt,number,full,ones_bit,e,l] <;> omega
  | cons b w ih =>
    rw [compareAt,ih,number]
    split <;> cases v : b.testBit i <;> cases r : a.testBit i <;>
      simp [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,full,ones_bit,l,v,r] <;> omega

theorem below_ok (w : List Nat) (i : Nat) (l : i<2388) (t : Nat) :
    (below w t).testBit i=true ↔ number w i<t := by
  simp [below,compare_ok _ _ l]

structure Schedule where
  lo : List Nat
  hi : List Nat

def stop (p : Schedule) (i : Nat) := min 1780 (number p.hi i)
def start (p : Schedule) (i : Nat) := min (stop p i) (number p.lo i)
def clamp (p : Schedule) (i t : Nat) := min (stop p i) (max t (start p i))
def active (p : Schedule) (t : Nat) :=
  below p.lo (t+1) &&& (full ^^^ below p.hi (t+1))

variable {i t n : Nat} {u : Path} {p : Schedule}

theorem on (l : i<2388) (h : t<1780) :
    (active p t).testBit i=true ↔ start p i≤t ∧ t<stop p i := by
  simp only [active,Nat.testBit_and,Nat.testBit_xor,ones_bit,decide_eq_true l,Bool.true_xor,
    Bool.and_eq_true,Bool.not_eq_true',below_ok _ _ l]
  rw [←Bool.not_eq_true,below_ok _ _ l]
  unfold start stop
  omega

abbrev Pair := Bool × Bool

def change (r s : Bool) (z : Pair) : Pair := (z.1 ^^ (r || s),z.2 ^^ (z.1 || r))

structure Map where
  a : Nat
  b : Nat
  c : Nat
  valid : Nat
  deriving DecidableEq

def Map.apply (f : Map) (i : Nat) (z : Pair) : Pair :=
  (z.1 ^^ f.a.testBit i,z.2 ^^ f.b.testBit i ^^ (f.c.testBit i && z.1))

/-- Prepend the current single step on active addresses. -/
def prepend (f : Map) (q : Nat) (u : Path) : Map :=
  let r := u.word >>> 1
  let e := r ||| (u.word >>> 2)
  ⟨f.a ^^^ (q &&& e),f.b ^^^ (q &&& (r ^^^ (f.c &&& e))),
   f.c ^^^ (q &&& (full ^^^ r)),f.valid &&& ((full ^^^ q) ||| ones (u.width-2))⟩

def build (p : Schedule) (t : Nat) (u : Path) : Nat → Map
  | 0 => ⟨0,0,0,full⟩
  | n+1 => prepend (build p (t+1) u.next n) (active p t) u

def known (u : Path) (i : Nat) (z : Pair) :=
  change (u.word.testBit (i+1)) (u.word.testBit (i+2)) z

theorem valid {f : Map} {q : Nat} (l : i<2388)
    (h : (prepend f q u).valid.testBit i=true) :
    f.valid.testBit i=true ∧ (q.testBit i=true → i+2<u.width) := by
  simp only [prepend,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,ones_bit,
    decide_eq_true l,Bool.and_eq_true] at h
  refine ⟨h.1,fun a => ?_⟩
  rw [a] at h
  simp at h
  omega

theorem compose (f : Map) (u : Path) (q : Nat) (l : i<2388) (z : Pair) :
    (prepend f q u).apply i z=f.apply i (if q.testBit i then known u i z else z) := by
  simp only [Map.apply,prepend,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftRight,ones_bit,decide_eq_true l,Nat.add_comm 1 i,Nat.add_comm 2 i]
  have eq : ∀a b c r s q x y : Bool,
      let w := if q then change r s (x,y) else (x,y)
      (x ^^ (a ^^ (q && (r || s))),
        y ^^ (b ^^ (q && (r ^^ (c && (r || s))))) ^^ ((c ^^ (q && (true ^^ r))) && x)) =
        (w.1 ^^ a,w.2 ^^ b ^^ (c && w.1)) := by decide +kernel
  exact eq _ _ _ _ _ _ _ _

def Along (p : Schedule) (t n i : Nat) (u : Path) (z : Nat → Pair) :=
  ∀d,d<n → (active p (t+d)).testBit i=true → i+2<(u.after d).width →
    z (t+d+1)=known (u.after d) i (z (t+d))

theorem follows {z : Nat → Pair} (l : i<2388) (h : t+n≤1780)
    (v : (build p t u n).valid.testBit i=true) (a : Along p t n i u z) :
    z (clamp p i (t+n))=(build p t u n).apply i (z (clamp p i t)) := by
  induction n generalizing t u with
  | zero => simp [Map.apply,build]
  | succ n ih =>
    rw [build] at v ⊢
    obtain ⟨g,w⟩ := valid l v
    have d : Along p (t+1) n i u.next z := by
      intro j e b c
      rw [show t+1+j=t+(j+1) by omega] at b ⊢
      exact a (j+1) (by omega) b c
    rw [show t+(n+1)=t+1+n by omega,ih (by omega) g d,compose _ _ _ l]
    congr 1
    split
    · rename_i m
      have k := (on l (by omega)).mp m
      have r := a 0 (by omega) m (w m)
      rw [show clamp p i t=t by unfold clamp;omega,
        show clamp p i (t+1)=t+1 by unfold clamp;omega]
      exact r
    rename_i m
    rw [on l (by omega)] at m
    rw [show clamp p i (t+1)=clamp p i t by unfold clamp;omega]

theorem interval {z : Nat → Pair} (l : i<2388)
    (v : (build p 0 u 1780).valid.testBit i=true) (a : Along p 0 1780 i u z) :
    z (stop p i)=(build p 0 u 1780).apply i (z (start p i)) := by
  have h := follows l (by omega) v a
  rw [show clamp p i (0+1780)=stop p i by unfold clamp stop;omega,
    show clamp p i 0=start p i by unfold clamp start;omega] at h
  exact h

end Rule30.TrackSpool.Quotient.Field.Window
