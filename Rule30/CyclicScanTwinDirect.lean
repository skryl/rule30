import Rule30.CyclicScanTwinLanes

/-! Two simultaneous data writes, with a third independent input in three
modes. With C high the eight commands preserve all four input pairs. -/
namespace Rule30.CyclicScan.Twin
open ForwardLoom.Braid
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Trio (Holds stored)
set_option Elab.async false

abbrev Mode := Fin 8
def cmd (m : Mode) := [17233673,17233790,17548493,4232261,17216882,17216774,17254521,17254437][m.val]!
def op (m : Mode) (s : Bool) : Op := ⟨17,26,cmd m ^^^ s.toNat,13⟩

def hi (m : Mode) (a b : Bool) := a ^^ m.val.testBit (if b then 1 else 2)
def lo (m : Mode) (b : Bool) := b ^^ m.val.testBit 0
def admits (m : Mode) (c : Bool) := c || (m==2) || (m==6) || (m==7)
def upper (m : Mode) (a b c : Bool) := if c then hi m a b else (a ^^ b) ^^ (m != 2)
def lower (m : Mode) (b c : Bool) := if c then lo m b else m==6

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
theorem directSafe (m : Mode) (s : Bool) : (op m s).Safe := by
  have h : ∀p : Mode, ∀d : Bool, shield (op p d) 0=true := by decide +kernel
  apply protectedOp (by change 13≤17;decide) (by change 26≤2*13;decide)
  intro a
  rw [show a.val=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)]
  exact h m s

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem directTest (m : Mode) (a b c s : Bool) (l : admits m c=true) :
    ∀e : Fin 256, Relay.test (op m s) 11 11 (stored a b c)
      (stored (upper m a b c) (lower m b c) s) e.val=true := by
  have h : ∀p : Mode,∀i j k t : Bool, admits p k=true →
      check (op p t) 11 11 (stored i j k) (stored (upper p i j k) (lower p j k) t) 8=true := by
    decide +kernel
  exact tested (k:=8) (by change 26+(11+8)-2*17=11;decide) (h m a b c s l)

variable {x y : Row} {a b c s : Bool} {m : Mode}

theorem direct (l : LeftEq x ((op m s).load y)) (h : Holds x a b c) (u : admits m c=true) :
    LeftEq (after x 17 (-9)) y ∧
      Holds (after x 17 (-9)) (upper m a b c) (lower m b c) s := by
  obtain ⟨f,g⟩ := readied (directSafe m s) l
  rw [show after x 17 (-9)=(op m s).turn x from
    (turn (op m s) x (-9) (by change (17:Int)-26= -9;decide)).symm]
  exact ⟨g, Relay.act (k:=8) f h (by change 11+2*17≤26+(11+8);decide) (directTest m a b c s u)⟩

theorem coupled (l : LeftEq x ((op 2 s).load y)) (h : Holds x a b c) :
    LeftEq (after x 17 (-9)) y ∧ Holds (after x 17 (-9)) (a ^^ b) (b && c) s := by
  have g : ∀i j k : Bool, admits 2 k=true ∧ upper 2 i j k=(i ^^ j) ∧ lower 2 j k=(j && k) :=
    by decide +kernel
  obtain ⟨u,p,q⟩ := g a b c
  rw [←p,←q]
  exact direct l h u

theorem reversible (l : LeftEq x ((op m s).load y)) (h : Holds x a b true) :
    LeftEq (after x 17 (-9)) y ∧ Holds (after x 17 (-9)) (hi m a b) (lo m b) s :=
  by
    have r := direct (m:=m) (s:=s) (a:=a) (b:=b) (c:=true) l h (by simp [admits])
    simp only [upper,lower,ite_true] at r
    exact r

theorem addOne :
    ∀a b : Bool, 2*(hi 3 a b).toNat+(lo 3 b).toNat=(2*a.toNat+b.toNat+1)%4 := by
  decide +kernel

theorem subOne :
    ∀a b : Bool, 2*(hi 5 a b).toNat+(lo 5 b).toNat=(2*a.toNat+b.toNat+3)%4 := by
  decide +kernel

end Rule30.CyclicScan.Twin
