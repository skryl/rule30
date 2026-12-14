import Rule30.QuickLibraryBraidTrace

/-!
Each record has two free bits. Its twelve phases meet at the same
boundary for every value of both bits. A separate 32-site launch
turns one more free bit into the initial address.
-/
namespace Rule30.Quick.Seven.Library.Braid
open Packet Plan.Packed

abbrev Record := Bool × Bool
abbrev Tape := Nat → Record

def select (a : Bool) (d : Record) := if a then d.2 else d.1

def fill := 0x252594b6594b652d9652594b6594965259496525949652d94b6594b652d9652d94b65

def initial (d : Record) :=
  fill ||| (if d.1 then 2^195 else 0) ||| (if d.2 then 2^263 else 0)

def launch (a : Bool) := 0x224890e5 ||| (if a then 2^20 else 0)

def tag (a : Bool) := if a then 0x33c else 0x3bc

def edge (t : Nat) := (0x6c3996 >>> (2*((11+t)%12))) % 4

def frame (d : Record) (p : Nat) :=
  evolve (join 1 274 (initial d) (launch false)) (p%12) % 2^274

private theorem spare (x n i : Nat) (b : Bool) (h : i≠n) :
    (x ||| (if b then 2^n else 0)).testBit i=x.testBit i := by
  cases b <;> simp [Nat.testBit_or,Nat.testBit_two_pow,h,Ne.symm h]

theorem initial_bits (d : Record) (i : Nat) :
    (initial d).testBit i =
      if i=195 then d.1 else if i=263 then d.2 else fill.testBit i := by
  by_cases u : i=195
  · subst i
    rcases d with ⟨l,r⟩
    cases l <;> cases r <;> decide +kernel
  by_cases v : i=263
  · subst i
    rcases d with ⟨l,r⟩
    cases l <;> cases r <;> decide +kernel
  rw [initial,spare _ _ _ _ v,spare _ _ _ _ u,if_neg u,if_neg v]

theorem launch_bits (a : Bool) (i : Nat) :
    (launch a).testBit i = if i=20 then a else Nat.testBit 0x224890e5 i := by
  by_cases u : i=20
  · subst i
    cases a <;> decide +kernel
  rw [launch,spare _ _ _ _ u,if_neg u]

theorem tag_bits (a : Bool) (i : Nat) :
    (tag a).testBit i = if i=7 then !a else Nat.testBit 0x33c i := by
  have e : tag a=0x33c ||| (if !a then 2^7 else 0) := by cases a <;> decide
  by_cases u : i=7
  · subst i
    cases a <;> decide +kernel
  rw [e,spare _ _ _ _ u,if_neg u]

theorem first (d : Record) : frame d 0=initial d := by
  rcases d with ⟨l,r⟩
  cases l <;> cases r <;> decide +kernel

theorem frame_mod (d : Record) {p q : Nat} (h : p%12=q%12) : frame d p=frame d q := by
  unfold frame
  rw [h]

theorem edge_mod {p q : Nat} (h : p%12=q%12) : edge p=edge q := by
  unfold edge
  rw [show (11+p)%12=(11+q)%12 by omega]

private theorem clock (d : Record) : ∀ t : Fin 12,
    frame d t.val % 4=edge t.val ∧
    update 1 (join 1 274 (frame d t.val) (edge t.val)) % 2^274=frame d (t.val+1) := by
  rcases d with ⟨l,r⟩
  cases l <;> cases r <;> decide +kernel

theorem period (d : Record) (p : Nat) :
    frame d p % 4=edge p ∧
    update 1 (join 1 274 (frame d p) (edge p)) % 2^274=frame d (p+1) := by
  have h := clock d ⟨p%12,by omega⟩
  rw [frame_mod d (p:=p) (q:=p%12) (by omega),edge_mod (p:=p) (q:=p%12) (by omega),
    frame_mod d (p:=p+1) (q:=p%12+1) (by omega)]
  exact h

variable {x : Row} {j : Int} {a : Bool} {d : Record} {p : Nat}

theorem boundary (h : Has x j 274 (frame d p)) : Has x j 2 (edge p) :=
  Trace.read h (by decide) (period d p).1

theorem transport (h : Has x j 274 (frame d p)) (q : Has x (j+274) 2 (edge p)) :
    Has (step x) (j+1) 274 (frame d (p+1)) :=
  Trace.read ((h.append q).after 1 (m:=274) (by decide)) (by decide) (period d p).2

theorem begin (h : Has x j 32 (launch a)) :
    Has (run x 11) (j+11) 10 (tag a) ∧
      ∀ t<11, Has (run x t) (j+↑t) 2 (edge t) := by
  constructor
  · exact Trace.read (h.after 11 (m:=10) (by decide)) (by decide)
      (by cases a <;> decide +kernel)
  have u : ∀ k : Fin 11, evolve (launch a) k.val%4=edge k.val := by
    cases a <;> decide +kernel
  intro t ht
  exact Trace.read (h.after t (m:=2) (by omega)) (by decide) (u ⟨t,ht⟩)

end Rule30.Quick.Seven.Library.Braid
