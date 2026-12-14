import Rule30.DyadicRuns

/-!
On three specified rays the first nonlinear return needs no coded
gaps or phase-dependent masks. All eight literal three-bit settings
are admitted. A single substitution of the twice-written switch
output is one of these settings.
-/
namespace Rule30.Dyadic.Core
open Diagonal.Packets
open Ground (right)
open Packet
open Switch (idle)

def Holds (r : Row) (n u : Nat) := ∀ i≥-(n:Int), r i=u.testBit (i+n).toNat

variable {r : Row} {n u : Nat}

theorem Holds.evolve (h : Holds r n u) (t : Nat) :
    Holds (right r t) n (Packet.evolve u t) := by
  intro i hi
  let j := (i+n).toNat
  have a : Has r (-(n:Int)) (j+1+2*t) u := by
    intro k hk
    rw [h _ (by omega),show (-↑n+↑k+↑n:Int).toNat=k by omega]
  have b := a.after t (m:=j+1) (by omega) j (by omega)
  rw [show -(n:Int)+t+j=i+t by unfold j;omega] at b
  exact b.symm

theorem Holds.drop (h : Holds r n u) (k : Nat) (small : k≤n) :
    Holds r (n-k) (u >>> k) := by
  intro i hi
  rw [h _ (by omega),Nat.testBit_shiftRight,
      show (i+↑n).toNat=k+(i+↑(n-k:Nat)).toNat by omega]

theorem Holds.atSite (h : Holds r n u) (i : Nat) (small : i≤n) :
    r (-(i:Int))=u.testBit (n-i) := by
  rw [h _ (by omega),show (-↑i+↑n:Int).toNat=n-i by omega]

theorem Holds.put (h : Holds r n u) (k : Nat) (b : Bool) :
    Holds (Forward.put r (-↑n+↑k) b) n (Forward.Cert.edit u k b) := by
  intro i hi
  let j := (i+n).toNat
  have a : Has r (-(n:Int)) (j+1) u := by
    intro l _
    rw [h _ (by omega),show (-↑n+↑l+↑n:Int).toNat=l by omega]
  have b' := Forward.Cert.edited a k b j (by omega)
  rw [show -(n:Int)+j=i by unfold j;omega] at b'
  exact b'.symm

def initial := 0x17eff0b

theorem seed : Holds reference.seed 24 initial := by
  intro i hi
  have w : reference.seed=Forward.put Switch.witness 0 true := by
    rw [← Switch.identify]
    funext j
    change Switch.row _ true j = Forward.put (Switch.row _ false) 0 true j
    have a : Switch.pad []=Switch.neutral := by funext k;simp [Switch.neutral,Switch.pad]
    by_cases e : j=0 <;> simp [Switch.row,Forward.put,a,e]
  rw [w,Forward.put]
  by_cases e : i=0
  · subst i;decide +kernel
  rw [if_neg e]
  by_cases lo : i<0
  · have f : agree 24 (Switch.patch >>> 131) initial=true := by decide +kernel
    have a : Has Switch.witness (-24) 24 (Switch.patch >>> 131) := by
      intro l hl
      rw [Nat.testBit_shiftRight,Switch.packed_patch _ (by omega)]
      congr 1;omega
    have b := (a.replace (Nat.le_refl _) f) (i+24).toNat (by omega)
    rw [show -24+↑(i+24).toNat=i by omega] at b
    exact b.symm
  rw [Switch.witness_top _ (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show initial<2^25 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

structure Bits3 where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq, Repr

def word (v : Bits3) := 0x2eaea0 + 8*v.a.toNat + 2*v.b.toNat + v.c.toNat

def next (v : Bits3) : Bits3 :=
  ⟨!v.a,v.b ^^ (!v.a),v.c ^^ ((!v.a) && v.b)⟩

def set (r : Row) (v : Bits3) :=
  Forward.put (Forward.put (Forward.put r (-18) v.a) (-20) v.b) (-21) v.c

def cells (r : Row) : Bits3 := ⟨r (-18),r (-20),r (-21)⟩

theorem literal {v : Bits3} (h : Holds r 21 (word v)) : cells r=v := by
  change Bits3.mk (r (-↑(18:Nat))) (r (-↑(20:Nat))) (r (-↑(21:Nat)))=v
  rw [h.atSite 18 (by decide),h.atSite 20 (by decide),h.atSite 21 (by decide)]
  rcases v with ⟨a,b,c⟩
  clear h
  decide +revert +kernel

theorem load {v : Bits3} (h : Holds r 21 (word v)) (w : Bits3) :
    Holds (set r w) 21 (word w) := by
  have a := ((h.put 3 w.a).put 1 w.b).put 0 w.c
  have f : Forward.Cert.edit (Forward.Cert.edit (Forward.Cert.edit
      (word v) 3 w.a) 1 w.b) 0 w.c=word w := by
    clear a h
    rcases v with ⟨a,b,c⟩
    rcases w with ⟨d,e,f⟩
    decide +revert +kernel
  rw [f] at a
  exact a

private theorem check (v : Bits3) : Packet.evolve (word v) 256=word (next v) := by
  rcases v with ⟨a,b,c⟩
  decide +revert +kernel

theorem update {v : Bits3} (h : Holds r 21 (word v)) :
    Holds (right r 256) 21 (word (next v)) := by
  have a := h.evolve 256
  rwa [check] at a

def count (v : Bits3) : Nat → Bits3
  | 0 => v
  | k+1 => next (count v k)

theorem clock {v : Bits3} (h : Holds r 21 (word v)) (k : Nat) :
    Holds (right r (256*k)) 21 (word (count v k)) := by
  induction k with
  | zero => rw [Nat.mul_zero,show right r 0=r by funext j;simp [right,run]];exact h
  | succ k ih => rw [Nat.mul_succ,Ground.add,count];exact update ih

theorem replace {v : Bits3} (h : Holds r 21 (word v)) (w : Bits3) (k : Nat) :
    cells (right (set r w) (256*k))=count w k := literal (clock (load h w) k)

def full : Bits3 := ⟨true,true,true⟩

theorem begin : Holds (right reference.seed 12) 21 (word full) := by
  have a := (seed.evolve 12).drop 3 (by decide)
  exact a

theorem recurring (k : Nat) :
    cells (right reference.seed (12+256*k))=count full k := by
  rw [Ground.add];exact literal (clock begin k)

end Rule30.Dyadic.Core
