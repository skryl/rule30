import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A blank-exterior initialization with one unsigned site per stored bit and two literal ordinary Rule 30 read sites.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

def install (a b : Bool) (s : Tape) := Machine.Fixed.supply 0 false (layout a b s)

theorem fixedPrefix : Prefix (fun s => Machine.Fixed.supply 0 false (assemble prepare s)) 856 :=
  (fixed (Field.head false).testBit 16).thenDo (append prepare)

theorem pins (a b : Bool) (s : Tape) :
    steps (install a b s) 2=
      RingScan.replace (RingScan.replace (steps (install false false s) 2) 883 a) 1007 b := by
  have u : steps (install a false s) 2=
      RingScan.replace (steps (install false false s) 2) 883 a :=
    switch fixedPrefix a false (block false (release s))
  have v : steps (install a b s) 2=RingScan.replace (steps (install a false s) 2) 1007 b :=
    switch (fixedPrefix.thenDo (widthBlock a)) b false (release s)
  rw [v,u]

theorem cold (a b : Bool) (s : Tape) :
    steps (install a b s) 1134 1653=a ∧ steps (install a b s) 2034 2861=b := by
  obtain ⟨p,d⟩ := Machine.Fixed.start 0 false (layout a b s)
  have z := Store.read (x:=Machine.Fixed.supply 0 false (layout a b s))
    (n:=16) (i:=0) (a:=a) (b:=b) (s:=s) (by decide) p d
  simp only [Nat.zero_add,Nat.reduceAdd,Nat.reduceMul] at z
  unfold install
  exact z

def image (a b : Bool) := Rec.concat (steps (install a b empty) 2) 2862 empty
def seed (a b : Bool) := RingScan.row (image a b)

theorem finite (a b : Bool) (z : Int) (hz : z< -2861 ∨ 0<z) : seed a b z=false := by
  rw [seed,RingScan.row]
  split
  · rfl
  rw [image,Rec.concat,if_neg (by omega)];rfl

theorem wiring (a b : Bool) (z : Int) :
    seed a b z=if z= -883 then a else if z= -1007 then b else seed false false z := by
  by_cases m : z< -2861 ∨ 0<z
  · rw [finite a b z m,finite false false z m,if_neg (by omega),if_neg (by omega)]
  rw [seed,seed,RingScan.row,RingScan.row,if_neg (by omega : ¬z>0),
    image,image,Rec.concat,Rec.concat,if_pos (by omega : (-z).toNat<2862),pins a b,
    RingScan.replace,RingScan.replace]
  by_cases e : z= -883
  · rw [if_pos e,if_neg (by omega),if_pos (by omega)]
  rw [if_neg e]
  by_cases u : z= -1007
  · rw [if_pos u,if_pos (by omega)]
  rw [if_neg u,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]

theorem ordinary (a b : Bool) :
    Rule30.run (seed a b) 1132 (-521)=a ∧
    Rule30.run (seed a b) 2032 (-829)=b := by
  have h : ∀j<2862,image a b j=steps (install a b empty) 2 j := fun _ l => if_pos l
  have u := Machine.Fixed.tickSame h 1132 1653 (by decide)
  have v := Machine.Fixed.tickSame h 2032 2861 (by decide)
  rw [←steps_add,show 2+1132=1134 from rfl,(cold a b empty).1] at u
  rw [←steps_add,show 2+2032=2034 from rfl,(cold a b empty).2] at v
  constructor
  · have q := congrFun (run_eq (image a b) 1132) 1653
    rw [u] at q
    exact q
  have q := congrFun (run_eq (image a b) 2032) 2861
  rw [v] at q
  exact q

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
