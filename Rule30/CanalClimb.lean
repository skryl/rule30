import Rule30.CanalAncestryWitness
import Rule30.CopperBack
import Rule30.MovingLinkGrowth

/-! A finite test for every possible previous row of a Canal prefix.
The two free bits straddling the eastern edge determine the rest by
left permutivity. West of the strip one complete link suffices to
forget both bits. -/
namespace Rule30.CanalClimb
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Ancestry

structure Stage where
  phase : Nat
  width : Nat
  word : Nat

def Stage.At (a : Stage) (x : Row) (d : Int) :=
  Lower x d a.phase ∧ Has x (d+1) a.width a.word

def link : Nat → Nat
  | 0 => 0xf3f95bdee6
  | 1 => 0x11c0f48423a
  | 2 => 0x1a6117ce74a
  | 3 => 0xbb3b07397b
  | 4 => 0x189c989cf08
  | 5 => 0xde7ede719c
  | 6 => 0x14382439ae7
  | 7 => 0x164c7e4ea38
  | 8 => 0x13f683f2b4d
  | 9 => 0x1c12c41e974
  | 10 => 0x63e6e22f16
  | 11 => 0xb43a3761b3
  | _ => 0x1964b51329c

def Stage.block (a : Stage) := Plan.Packed.join 1 41 (link a.phase) a.word

variable {x : Row} {d : Int} {p : Nat} {a b : Stage}

set_option maxHeartbeats 4000000 in
theorem pattern (hp : p<13) (i : Nat) (hi : i<41) :
    (link p).testBit i=ground p (40-i) := by
  have r : ∀ q : Fin 13, ∀ j : Fin 41,
      (link q.val).testBit j.val=ground q.val (40-j.val) := by decide +kernel
  exact r ⟨p,hp⟩ ⟨i,hi⟩

theorem pack (h : a.At x d) (l : a.phase<13) :
    Has x (d-41+1) (41+a.width) a.block := by
  have g : Has x (d-41+1) 41 (link a.phase) := by
    intro i hi
    rw [show d-41+1+↑i=d-↑(40-i:Nat) by omega,h.1,pattern l i hi]
  have w := h.2
  rw [show d+1=d-41+1+↑(41:Nat) by omega] at w
  exact g.append w

theorem unpack (e : Lower x (d-41) (a.phase+1)) (l : a.phase<13)
    (g : Has x (d-41+1) (41+a.width) a.block) : a.At x d := by
  obtain ⟨u,v⟩ := Has.split g
  rw [show d-41+1+↑(41:Nat)=d+1 by omega] at v
  refine ⟨?_,v⟩
  have f := (MovingLink.Course.extend (p:=a.phase) 1 e).mpr
  rw [show d-41+41*↑(1:Nat)=d by omega] at f
  apply f
  intro i
  exact (u i.val i.isLt).symm.trans (pattern l _ i.isLt)

/-- A step either stays at the present station or moves one station west
in reverse time. The supplied integers only propose the four preimages. -/
def valid (a b : Stage) (jump : Bool) (f : Nat → Nat) :=
  let m := 41+a.width
  let k := if jump then b.width else 41+b.width
  let w := if jump then b.word else b.block
  decide (a.phase<13) && decide (b.phase<13) &&
    (a.phase == (if jump then b.phase else (b.phase+1)%13)) &&
    decide (k≤m+1) && [0,1,2,3].all fun z =>
      correct a.block m z (f z) && agree k (f z >>> 1) w

theorem prior {jump : Bool} {f : Nat → Nat} (c : valid a b jump f=true)
    (h : a.At (step x) d) : b.At x (if jump then d-41 else d) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at c
  obtain ⟨⟨⟨⟨l,r⟩,e⟩,k⟩,u⟩ := c
  have a' := pack h l
  have q := Copper.retreat h.1
  obtain ⟨z,hz,g⟩ := tailPair x (d-41+↑(41+a.width:Nat))
  have m := reconstruct a' g
  rw [uniquePreimage (u z hz).1] at m
  have y : Has x (d-41+1) (41+a.width+1) (f z >>> 1) := by
    intro i hi
    rw [Nat.testBit_shiftRight,m _ (by omega)]
    congr 1
    omega
  have o := y.replace k (u z hz).2
  cases jump with
  | true => exact ⟨q.phase (by simp at e;omega),o⟩
  | false => exact unpack (q.phase (by simp at e;omega)) r o

end Rule30.CanalClimb
