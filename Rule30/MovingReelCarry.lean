import Rule30.MovingReelContact

/-! Three consecutive, independently writable inputs. In five
ticks the output becomes the high digit of the next station.
The incoming two lower digits are literal program bits. -/
namespace Rule30.MovingReel
open Packet Plan.Packed
open Routing (Op)
open Routing.Op (LeftEq readied)

def pins (a b c : Bool) := (digits (!a) (!b) c).val
def Holds (x : Row) (a b c : Bool) := Has x 0 3 (pins a b c)

def carry (u v : Bool) : Op := ⟨5,8,223 ^^^ (2*u.toNat+v.toNat),4⟩

def after (x : Row) : Row := fun i => run x 5 (i-3)

theorem carry.safe (u v : Bool) : (carry u v).Safe := by
  refine ⟨by change 4≤5;decide,by change 8≤2*4;decide,?_⟩
  cases u <;> cases v <;> decide +kernel

theorem carry.pass (u v a b c : Bool) :
    ∀ z : Fin 4, (carry u v).gate 3 (pins a b c) (pins (rule a b c) u v) z.val=true :=
  by decide +revert +kernel

theorem carry.header (u v : Bool) (z : Fin 4) :
    (carry u v).bits.testBit (4+z.val)=(13:Nat).testBit z.val := by decide +revert

theorem carry.turn (u v : Bool) (x : Row) : (carry u v).turn x=after x := by
  funext i
  change run x 5 (i+5-8)=run x 5 (i-3)
  congr 1
  omega

variable {x y : Row} {a b c u v : Bool}

theorem Holds.raw (h : Holds x a b c) (g : (carry u v).Present x) : Triple x 0 a b c := by
  apply Has.append (n:=4) (m:=3)
  · intro i l
    rw [←carry.header u v ⟨i,l⟩,g _ (by change 4+i<8;omega)]
    congr 1
    change (-8:Int)+↑(4+i) = 0-4+↑i
    omega
  exact h

theorem Holds.step (h : Holds x a b c) (g : LeftEq x ((carry u v).load y)) :
    run x 4 0=rule a b c ∧ LeftEq (after x) y ∧ Holds (after x) (rule a b c) u v := by
  obtain ⟨q,r⟩ := readied (carry.safe u v) g
  have z := Op.act (carry.safe u v) q h (carry.pass u v a b c)
  rw [carry.turn] at r z
  exact ⟨(h.raw q).emit,r,z⟩

theorem Holds.changed (h : Holds x a b c) (g : LeftEq x ((carry u v).load y))
    (i j k : Bool) :
    let w := assign x 0 i j k
    run w 4 0=rule i j k ∧ LeftEq (after w) y ∧ Holds (after w) (rule i j k) u v := by
  have r := (h.raw (readied (carry.safe u v) g).1).assigned i j k
  have t : Holds (assign x 0 i j k) i j k := (Has.split (m:=3) r).2
  apply t.step
  intro d l
  rw [assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),g _ l]

end Rule30.MovingReel
