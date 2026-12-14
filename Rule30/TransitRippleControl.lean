import Rule30.TransitPostReach

/-!
A five-bit controller on a blank right tail. A, B and D generate a
periodic train of commands. E is a literal writable digit. The
neighboring digit H is read directly whenever E is clear and
otherwise needs a correction depending on A, B and D. Each command
subtracts its bit from EH, with E least significant. The two
digits are ready for the next command after the same 128 ticks.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)

structure Low where
  a : Bool
  b : Bool
  d : Bool
  e : Bool
  h : Bool
  deriving DecidableEq, Repr

def Low.next (q : Low) : Low :=
  ⟨!q.a, q.b ^^ !q.a, q.d ^^ (!q.a || q.b), q.e ^^ q.d, q.h ^^ (q.d && !q.e)⟩

def Low.active (q : Low) := q.d && !q.e && !q.h
def Low.c (q : Low) := q.h ^^ (q.e && !q.a && (q.b ^^ q.d))
def Low.bits (q : Low) :=
  4*(0x42fe00+24*q.a.toNat+4*q.b.toNat+q.d.toNat)+2*q.e.toNat+q.c.toNat

def Low.seed (q : Low) : Row := fun j =>
  if 13≤j then q.bits.testBit (j-13).toNat else false

def Ready (x : Row) (q : Low) := ∀ j : Int, 13≤j → x j=q.seed j

def observe (x : Row) : Low :=
  ⟨x 19,x 17,x 15,x 14,x 13 ^^ (x 14 && !x 19 && (x 17 ^^ x 15))⟩

variable {x : Row} {q : Low}

theorem Low.ready (q : Low) : Ready q.seed q := fun _ _ => rfl

private theorem layout (q : Low) :
    q.seed 13=q.c ∧ q.seed 14=q.e ∧ q.seed 15=q.d ∧ q.seed 16=false ∧
    q.seed 17=q.b ∧ q.seed 18=q.a ∧ q.seed 19=q.a ∧ q.bits<2^25 := by
  cases q
  exact (show ∀ a b d e h : Bool, let z : Low := ⟨a,b,d,e,h⟩
    z.seed 13=z.c ∧ z.seed 14=z.e ∧ z.seed 15=z.d ∧ z.seed 16=false ∧
    z.seed 17=z.b ∧ z.seed 18=z.a ∧ z.seed 19=z.a ∧ z.bits<2^25 by decide +kernel) _ _ _ _ _

theorem Ready.cells (r : Ready x q) :
    x 13=q.c ∧ x 14=q.e ∧ x 15=q.d ∧ x 16=false ∧
    x 17=q.b ∧ x 18=q.a ∧ x 19=q.a := by
  rw [r _ (by decide),r 14 (by decide),r 15 (by decide),
    r 16 (by decide),r 17 (by decide),r 18 (by decide),r 19 (by decide)]
  obtain ⟨c,e,d,z,b,a,u,_⟩ := layout q
  exact ⟨c,e,d,z,b,a,u⟩

theorem Ready.observe (r : Ready x q) : Ripple.observe x=q := by
  obtain ⟨c,e,d,_,b,_,a⟩ := r.cells
  rw [Ripple.observe,c,e,d,b,a,Low.c,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem Ready.end (r : Ready x q) (j : Int) (gt : 37<j) : x j=false := by
  rw [r _ (by omega),Low.seed,if_pos (by omega)]
  apply Nat.testBit_lt_two_pow
  have le : 25≤(j-13).toNat := by omega
  exact Nat.lt_of_lt_of_le (layout q).2.2.2.2.2.2.2
    (Nat.pow_le_pow_right (by decide) le)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem Low.program (q : Low) : Packet.evolve q.bits 128=q.next.bits := by
  cases q
  exact (show ∀ a b d e h : Bool, let z : Low := ⟨a,b,d,e,h⟩
    Packet.evolve z.bits 128=z.next.bits by decide +kernel) _ _ _ _ _

/-- The complete half-line to the right of the working memory
returns to the same code family for every possible lower tape. -/
theorem Ready.next (r : Ready x q) : Ready (frame x 128) q.next := by
  intro j lo
  let i := (j-13).toNat
  have has : Packet.Has x 13 (i+1+2*128) q.bits := by
    intro k _
    rw [r _ (by omega),Low.seed,if_pos (by omega),show ((13:Int)+k-13).toNat=k by omega]
  have after := has.after (m:=i+1) 128 (Nat.le_refl _) i (by omega)
  rw [Low.program,show (13:Int)+↑(128:Nat)+i=j+↑(128:Nat) by unfold i;omega] at after
  rw [Low.seed,if_pos lo]
  exact after.symm

/-- E is written on the very first tick and read unchanged in
value at the next command. When E is clear H is written as well. -/
theorem Ready.write (r : Ready x q) :
    frame x 1 14=(x 14 ^^ x 15) ∧
    frame x 128 14=frame x 1 14 ∧
    (x 14=false → frame x 1 13=(x 13 ^^ x 15) ∧
      (Ripple.observe (frame x 128)).h=frame x 1 13) := by
  obtain ⟨c,e,d,z,_⟩ := r.cells
  rw [r.next.cells.2.1,r.next.observe,show 1=0+1 by rfl,West.tick,West.tick,Ruler.origin]
  change localRule (x 14) (x 15) (x 16)=_ ∧ _=localRule (x 14) (x 15) (x 16) ∧
    (x 14=false → localRule (x 13) (x 14) (x 15)=_ ∧ _=localRule (x 13) (x 14) (x 15))
  rw [c,e,d,z]
  simp only [localRule,Low.next,Low.c,Bool.or_false]
  exact ⟨trivial,trivial,fun h => by simp [h]⟩

theorem Ready.borrow (r : Ready x q) :
    q.active=true ↔ x 15=true ∧ x 14=false ∧ x 13=false := by
  obtain ⟨c,e,d,_⟩ := r.cells
  rw [c,e,d,Low.active,Low.c]
  cases h : q.e <;> simp

end Rule30.Transit.Ripple
