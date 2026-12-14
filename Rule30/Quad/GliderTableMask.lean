import Rule30.Quad.GliderFrontierPath

/-!
A compact certificate for long crossings. The schedule supplies
only the number of newly fixed bits at each step. Work backwards
from the demanded output set, checking each intermediate set for
the proposed promotion and inclusion in the next demand.
-/
namespace Rule30.Quad.Glider.Table
open Ruler Packet Plan.Packed
open Center.Masks (full zeroes)
open Frontier (Reach permit trim fill)

def spread (d : Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => spread d ((a ||| a <<< (2^k)) &&& zeroes d k) k

def select (d v : Nat) (s : Nat) : Nat → Nat
  | 0 => s
  | c+1 =>
    let u := select d (v >>> 1) s c
    let both := u &&& (u >>> (2^(d-1)))
    spread d both (d-1) <<< (v &&& 1)

/-- The output of select is only a candidate. Both the claimed
agreement and coverage of all subsequent possibilities are checked
before admitting a single input. -/
def back (d n a c s : Nat) :=
  let v := update 1 a >>> (n-2)
  let u := select d v s c
  let f := trim d v u c
  let z := fill d c f.2
  if 2≤n ∧ c≤d ∧ f.1=true ∧ z &&& s=z
  then permit d u (a.testBit (n-2)) (a.testBit (n-2+1)) else 0

variable {x : Row} {j : Int} {d n a c s : Nat}

theorem advance (h : Reach x j d n a (back d n a c s)) :
    2≤n ∧ Reach (frame x 1) j d (n-2+c) (update 1 a) s := by
  let u := select d (update 1 a >>> (n-2)) s c
  rw [back] at h
  split at h
  next p =>
    obtain ⟨lo,hi,k,e⟩ := p
    have v := Frontier.advance (c:=c) (u:=u) h (by
      rw [Frontier.check]
      simp only [decide_eq_true lo,decide_eq_true hi,u,Nat.and_self,beq_self_eq_true,
        Bool.true_and]
      exact k)
    have z := congrArg (fun w : Nat => w.testBit (Center.Reverse.word (frame x 1)
      (j+↑(n-2+c:Nat)) d)) e
    change ((Frontier.next d n a c u) &&& s).testBit _=(Frontier.next d n a c u).testBit _ at z
    simp only [Nat.testBit_and,v.extra,Bool.true_and] at z
    exact ⟨lo,v.known,z⟩
  have bad := h.extra
  simp at bad

end Rule30.Quad.Glider.Table
