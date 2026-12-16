import Rule30.ForwardLoomBraidCascadeFinite

/-! A serial Rule 110 gate with three fully substitutable physical
inputs. Its answer is the high cell of another station of the same
format. Only the first input comes from the preceding answer. -/
namespace Rule30.ForwardLoom.Braid.Chain110
open Routing (Op)
open Packet (Has evolve agree)
open Plan.Packed (join)
open Scan (rule110)

def stored (a : Bool) := 144+2048*a.toNat
def latch (a b : Bool) := if b then (if a then 22537 else 6153 : Nat) else 30217
def Holds (x : Row) (a : Bool) := Has x 0 12 (stored a)
def Active (x : Row) (a b : Bool) := Has x 0 15 (latch a b)
def middle (b : Bool) : Op := ⟨13,23,if b then 7673154 else 7718061,12⟩
def last (c : Bool) : Op := ⟨13,20,if c then 375418 else 368343,10⟩
def instruction (b c : Bool) (y : Row) := (middle b).load ((last c).load y)

def rewrite (r i : Nat) (v : Bool) := r ^^^ (if r.testBit i=v then 0 else 2^i)

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem safeMiddle (b : Bool) : (middle b).Safe := by
  have h : ∀s : Bool,∀i : Fin 2,∀j : Fin 8,(middle s).guard i.val j.val=true :=
    by decide +kernel
  exact ⟨by change 12≤13;decide,by change 23≤24;decide,h b⟩

theorem safeLast (c : Bool) : (last c).Safe := by
  have h : ∀s : Bool,∀i : Fin 1,∀j : Fin 64,(last s).guard i.val j.val=true :=
    by decide +kernel
  exact ⟨by change 10≤13;decide,by change 20≤20;decide,h c⟩

theorem middleTable : ∀a b : Bool,∀z : Fin 64,
    let r := evolve (join 1 23 (middle b).bits (join 1 12 (stored a) z.val)) 9
    r.testBit 15=b ∧ ∀v : Bool,agree 15 (evolve (rewrite r 15 v) 4) (latch a v)=true := by
  decide +kernel

theorem lastTable : ∀a b c : Bool,∀z : Fin 8,
    let r := evolve (join 1 20 (last c).bits (join 1 15 (latch a b) z.val)) 8
    r.testBit 13=c ∧ ∀w : Bool,
      agree 12 (evolve (rewrite r 13 w) 5) (stored (rule110 a b w))=true := by
  decide +kernel

theorem inject {x : Row} {j : Int} {n z i : Nat} (h : Has x j n z)
    (v : Bool) : Has (edit x (j+↑i) v) j n (rewrite z i v) := by
  intro k l
  rw [rewrite,Nat.testBit_xor,edit]
  by_cases a : k=i
  · subst k
    split <;> rename_i e <;> cases g : z.testBit i <;> cases v <;> simp_all [Nat.testBit_two_pow]
  rw [if_neg (show j+↑i≠j+↑k by omega),←h k l]
  split
  · simp
  rw [Nat.testBit_two_pow]
  simp [Ne.symm a]

theorem Holds.pin {x : Row} {a : Bool} (h : Holds x a) : x 11=a := by
  have g : ∀u : Bool,(stored u).testBit 11=u := by decide +kernel
  exact (h 11 (by decide)).symm.trans (g a)

theorem Holds.set {x : Row} {a : Bool} (h : Holds x a) (u : Bool) :
    Holds (edit x 11 u) u := by
  have g : ∀v w : Bool,rewrite (stored v) 11 w=stored w := by decide +kernel
  have z := inject (i:=11) h u
  rwa [g] at z

end Rule30.ForwardLoom.Braid.Chain110
