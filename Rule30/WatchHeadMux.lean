import Rule30.Crossing.BankTape

/-!
A direct 16-tick address handoff. The two data sites move with the
right edge throughout one transaction. At the handoff the two written
bits flank the selector. Reading this triple only needs the five
fixed cells below it. Both exterior half-lines remain arbitrary.
-/
namespace Rule30.HeadMux
open Packet Plan.Packed Routing PhaseReader PhaseReader.Memory.Route Strip

inductive Card where
  | pair (a b : Bool)
  | pad

def Card.a : Card → Bool
  | .pair x _ => x
  | .pad => false

def Card.b : Card → Bool
  | .pair _ y => y
  | .pad => true

/-- The periodic supply uses a second spelling of 01. -/
def code : Card → Nat
  | .pair a b => (if a then 0xca21d9 else 0xe4911b) + 32*b.toNat
  | .pad => 0x2b6f76

def command (d : Card) : Op := ⟨16,24,code d,0⟩

def writeA (a p : Bool) := a ^^ !p
def writeB (b p : Bool) := b ^^ p
def choose (a b p : Bool) := if p then b else a
def next (d : Card) (p : Bool) := choose (writeA d.a p) (writeB d.b p) p

def setup (a b p : Bool) : Nat := 30 + 16*b.toNat + 128*p.toNat + 512*(!a).toNat
def record (a b p : Bool) : Nat := 17 + 32*b.toNat + 64*p.toNat + 128*a.toNat

def Address (x : Row) (p : Bool) := Has x 0 2 (2*p.toNat)
def Before (x : Row) (a b p : Bool) := Has x 0 10 (setup a b p)
def Stored (x : Row) (a b p : Bool) := Has x 0 8 (record a b p)
def reads (x : Row) (a b : Bool) := x 7 = a ∧ x 5 = b

/-- Coordinates relative to the low end of the new record. -/
def view (x : Row) (t : Nat) : Row := atSite (front x t) (-24)

variable {x y : Row} {a b p : Bool} {d : Card}

theorem pair_masks (a b : Bool) :
    code (.pair a b) =
      (0xe4911b ^^^ (if a then 0x2eb0c2 else 0) ^^^ (if b then 32 else 0)) := by
  cases a <;> cases b <;> decide

theorem selected (d : Card) (p : Bool) : next d p = !choose d.a d.b p := by
  cases p <;> simp [next,choose,writeA,writeB]

theorem Address.read (h : Address x p) : x 0 = false ∧ x 1 = p := by
  have u : (2*p.toNat).testBit 0 = false ∧ (2*p.toNat).testBit 1 = p := by
    cases p <;> decide
  exact ⟨(h 0 (by decide)).symm.trans u.1,(h 1 (by decide)).symm.trans u.2⟩

theorem Before.read (h : Before x a b p) :
    x 5 = b ∧ x 7 = p ∧ x 9 = !a := by
  have u : (setup a b p).testBit 5 = b ∧ (setup a b p).testBit 7 = p ∧
      (setup a b p).testBit 9 = !a := by cases a <;> cases b <;> cases p <;> decide
  exact ⟨(h 5 (by decide)).symm.trans u.1,(h 7 (by decide)).symm.trans u.2.1,
    (h 9 (by decide)).symm.trans u.2.2⟩

theorem Stored.read (h : Stored x a b p) : reads x a b ∧ x 6 = p := by
  have u : (record a b p).testBit 7 = a ∧ (record a b p).testBit 5 = b ∧
      (record a b p).testBit 6 = p := by cases a <;> cases b <;> cases p <;> decide
  exact ⟨⟨(h 7 (by decide)).symm.trans u.1,(h 5 (by decide)).symm.trans u.2.1⟩,
    (h 6 (by decide)).symm.trans u.2.2⟩

private theorem localStep {n w t k v : Nat} (h : Has x 0 n w)
    (fits : k+2*t ≤ n) (check : agree k (evolve w t) v = true) :
    Has (front x t) 0 k v := by
  have r := (h.after (m:=k) t fits).replace (Nat.le_refl _) check
  intro i hi
  rw [r _ hi,front]
  congr 1
  omega

theorem Before.write (h : Before x a b p) :
    Stored (front x 1) (writeA a p) (writeB b p) p := by
  exact localStep h (by decide) (by cases a <;> cases b <;> cases p <;> decide +kernel)

private theorem extra (x : Row) (j : Int) (n : Nat) :
    ∃ z : Fin (2^n), Has x j n z.val := by
  let f (i : Nat) := x (j+i)
  refine ⟨⟨_,pack_lt f n⟩,?_⟩
  intro i hi
  simp [pack_bit,hi,f]

/-- The refreshed address depends on either actual stored site,
even with every other bit above the packet arbitrary. -/
theorem Stored.emit (h : Stored x a b p) : Address (front x 4) (choose a b p) := by
  obtain ⟨v,k⟩ := extra x (0+↑(8:Nat)) 2
  have tab : ∀ a b p : Bool, ∀ z : Fin 4,
      agree 2 (evolve (join 1 8 (record a b p) z.val) 4)
        (2*(choose a b p).toNat) = true := by decide +kernel
  exact localStep (Has.append h k) (by decide) (tab a b p v)

private def input (d : Card) (p : Bool) := join 1 24 (code d) (2*p.toNat)

private theorem assembled (c : (command d).Present x) (h : Address x p) :
    Has x (-24) 26 (input d p) := by
  apply Has.append (j:= -24) (n:=24) (m:=2) c
  rw [show -(24:Int)+↑(24:Nat)=0 by omega]
  exact h

theorem view_add (x : Row) (s t : Nat) :
    view x (s+t) = front (view x s) t := by
  rw [view,view,combine,Connect.local_eq]

theorem view_end (x : Row) (d : Card) : view x 16 = (command d).turn x := by
  rw [Connect.turn_eq]
  rfl

theorem old (c : (command d).Present x) : reads (view x 0) d.a d.b := by
  have t : (code d).testBit 7 = d.a ∧ (code d).testBit 5 = d.b := by
    cases d with
    | pad => decide +kernel
    | pair a b => cases a <;> cases b <;> decide +kernel
  exact ⟨(c 7 (by change 7<24;decide)).symm.trans t.1,(c 5 (by change 5<24;decide)).symm.trans t.2⟩

theorem reread (c : (command d).Present x) (h : Address x p) :
    reads (view x 9) d.a d.b := by
  have u := (assembled c h).after (m:=8) 9 (by decide)
  have t : (evolve (input d p) 9).testBit 7 = d.a ∧
      (evolve (input d p) 9).testBit 5 = d.b := by
    cases d with
    | pad => cases p <;> decide +kernel
    | pair a b => cases a <;> cases b <;> cases p <;> decide +kernel
  exact ⟨(u 7 (by decide)).symm.trans t.1,(u 5 (by decide)).symm.trans t.2⟩

set_option maxHeartbeats 4000000 in
private theorem prep (d : Card) (p : Bool) (z : Fin 64) :
    agree 10 (evolve (join 1 26 (input d p) z.val) 11) (setup d.a d.b p) = true := by
  cases d with
  | pad => decide +revert +kernel
  | pair a b => decide +revert +kernel

theorem preload (c : (command d).Present x) (h : Address x p) :
    Before (view x 11) d.a d.b p := by
  obtain ⟨v,k⟩ := extra x (-24+↑(26:Nat)) 6
  have u := (assembled c h).append k
  have z := (u.after (m:=10) 11 (by decide)).replace (m:=10)
    (by decide) (prep d p v)
  intro i hi
  rw [z _ hi,view,atSite,front]
  congr 1
  omega

theorem written (c : (command d).Present x) (h : Address x p) :
    Stored (view x 12) (writeA d.a p) (writeB d.b p) p := by
  rw [show 12=11+1 by decide,view_add]
  exact (preload c h).write

theorem handoff (c : (command d).Present x) (h : Address x p) :
    Address ((command d).turn x) (next d p) := by
  rw [← view_end,show 16=12+4 by decide,view_add]
  exact (written c h).emit

end Rule30.HeadMux
