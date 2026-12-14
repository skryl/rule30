import Rule30.MiniArchive

/-!
One Rule 30 block changes exactly one of two independent target bits.
The high result becomes a selector between the low result and a third
bit. Every higher continuation is permitted at both interfaces.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)
open Packet Plan.Packed

/-- The first two bits specify the side input z as a unary function of x.
c and d are the old high and low data. e is the old controller bit. -/
structure Card where
  z0 : Bool
  z1 : Bool
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq, Repr

def side (p : Card) (x : Bool) := if x then p.z1 else p.z0

def bank (p : Card) (x : Bool) := p.d ^^ (!x)

def select (p : Card) (x : Bool) := p.c ^^ x

def mux (a b z : Bool) := if b then a else z

def act (p : Card) (x : Bool) := p.e ^^ mux (bank p x) (select p x) (side p x)

/-- The reader implements a second selection when the side input is x. -/
theorem dual (c d e x : Bool) :
    act ⟨false,true,c,d,e⟩ x = (e ^^ (if d then x else c)) := by
  decide +revert +kernel

def guard (a b c : Bool) :=
  if a then
    if b then (if c then 129440 else 98668) else (if c then 126048 else 130044)
  else
    if b then (if c then 129252 else 7624) else (if c then 130244 else 129644)

def pair (d c : Bool) := d.toNat + 2*c.toNat

def writer (p : Card) := guard p.z0 p.z1 p.c + pair p.d p.c

def reader (e : Bool) := 34 + e.toNat

def triple (a b z : Bool) := pair a b + 4*z.toNat

theorem low_bits (p : Card) :
    (writer p).testBit 0 = p.d ∧ (writer p).testBit 1 = p.c := by
  rcases p with ⟨a,b,c,d,e⟩
  change ((guard a b c+pair d c).testBit 0=d ∧ (guard a b c+pair d c).testBit 1=c)
  clear e
  decide +revert +kernel

theorem triple_bits (a b z : Bool) : (triple a b z).testBit 0=a ∧
    (triple a b z).testBit 1=b ∧ (triple a b z).testBit 2=z := by
  decide +revert +kernel

theorem packed (r : Row) (i : Int) (n : Nat) :
    ∃ a : Fin (2^n), Has r i n a.val := by
  let f (j : Nat) := r (i+j)
  refine ⟨⟨pack f n,pack_lt _ _⟩,?_⟩
  intro j hj
  simp [pack_bit,hj,f]

theorem bit_at {r : Row} {i : Int} {n w : Nat} (h : Has r i n w)
    (k : Nat) (hk : k<n) : r (i+k)=w.testBit k := (h _ hk).symm

theorem convert {r : Row} {i : Int} {n w : Nat} (h : Has r i n w)
    {t m v : Nat} (fit : m+2*t≤n) (ok : agree m (evolve w t) v = true) :
    Has (right r t) i m v := by
  have e := (h.after t (m:=m) fit).replace (Nat.le_refl _) ok
  intro l hl
  rw [e _ hl,Ground.right,show i+t+l=i+l+t by omega]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
private theorem write_check : ∀ a b g c d x : Bool, ∀ v : Fin 64,
    agree 3 (evolve (join 1 18 (guard a b g + pair d c) (x.toNat+2*v.val)) 11)
      (triple (d ^^ (!x)) (c ^^ x) (if x then b else a)) = true := by
  decide +kernel

theorem write {r : Row} {i : Int} {a b g c d x : Bool}
    (h : Has r i 18 (guard a b g + pair d c)) (hx : r (i+18)=x) :
    Has (right r 11) i 3 (triple (d ^^ (!x)) (c ^^ x) (if x then b else a)) := by
  obtain ⟨v,hv⟩ := packed r (i+19) 6
  have h1 : Has r (i+↑(18:Nat)) 7 (x.toNat+2*v.val) := by
    intro k hk
    cases k with
    | zero => cases x <;> simpa [Nat.testBit_zero, Nat.add_mod] using hx.symm
    | succ k =>
      rw [Nat.testBit_succ,show (x.toNat+2*v.val)/2=v.val by cases x <;> simp <;> omega,
        hv k (by omega),show i+↑(18:Nat)+↑(k+1:Nat)=i+19+k by omega]
  exact convert (h.append h1) (by decide) (write_check _ _ _ _ _ _ v)

private theorem read_check : ∀ e a b z : Bool, ∀ v : Fin 4,
    agree 1 (evolve (join 1 6 (reader e) (join 1 3 (triple a b z) v.val)) 5)
      (e ^^ mux a b z).toNat = true := by
  decide +kernel

theorem read {r : Row} {i : Int} {e a b z : Bool}
    (h : Has r i 6 (reader e)) (k : Has r (i+6) 3 (triple a b z)) :
    right r 5 i = (e ^^ mux a b z) := by
  obtain ⟨v,hv⟩ := packed r (i+6+↑(3:Nat)) 2
  have u : Has r (i+↑(6:Nat)) (3+2) (join 1 3 (triple a b z) v.val) := k.append hv
  have f := convert (h.append u) (by decide) (read_check e a b z v)
  have j := bit_at f 0 (by decide)
  cases w : (e ^^ mux a b z) <;> simpa [w] using j

end Rule30.Switch
