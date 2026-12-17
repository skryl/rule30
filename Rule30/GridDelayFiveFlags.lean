import Rule30.GridDelayFiveClock

/-!
Two all-positive tests at every tick. Seven simultaneous highs
identify each output phase. A further high at ray -29 fires exactly
when that generated output is one. The tests use no time input.
-/
namespace Rule30.Grid.DelayWord.Five.Clock
open Ruler (frame)
open HiddenTile (Strip)
open Receiver (evolved)

def guard (x : Row) (ordinary : Bool) : Bool :=
  if ordinary then
    x (-20) && x (-18) && x (-16) && x (-15) && x (-14) && x (-12) && x (-1)
  else
    x (-21) && x (-19) && x (-15) && x (-12) && x (-10) && x (-9) && x 1

def flag (x : Row) (ordinary : Bool) := guard x ordinary && x (-29)
def offset (ordinary : Bool) : Nat := if ordinary then 35 else 236
def unpack (x : Nat) : Row := fun i => x.testBit (i+21).toNat

def chunk (i : Nat) :=
  match i with
  | 0 => 0x1f00000
  | 1 => 0x1f00235
  | 2 => 0x1f00137
  | 3 => 0x1f0032f
  | 4 => 0x1f0002b
  | 5 => 0x1f0021a
  | 6 => 0x1f00102
  | 7 => 0x1f00308
  | 8 => 0x1f00002
  | 9 => 0x1f00237
  | 10 => 0x1f00134
  | 11 => 0x1f0032d
  | 12 => 0x1f00029
  | 13 => 0x1f00218
  | 14 => 0x1f00101
  | _ => 0x1f0030b

theorem added (a b x : Nat) : evolved (a+b) x=evolved b (evolved a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,evolved,ih,evolved]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10000000 in
theorem masks (t : Nat) (h : t<512) (b : Bool) :
    guard (unpack (evolved t base)) b=decide (t=offset b) := by
  have p : ∀ a : Fin 16,evolved (32*a.val) base=chunk a.val := by decide +kernel
  have f : ∀ (a : Fin 16) (j : Fin 32) (d : Bool),
      guard (unpack (evolved j.val (chunk a.val))) d=decide (32*a.val+j.val=offset d) :=
    by decide +kernel
  have e := f ⟨t/32,by omega⟩ ⟨t%32,by omega⟩ b
  dsimp only at e
  rw [←p ⟨t/32,by omega⟩,←added,show 32*(t/32)+t%32=t by omega] at e
  exact e

theorem same_guard {x y : Row} (h : ∀ i,-21≤i → i≤3 → x i=y i) (b : Bool) :
    guard x b=guard y b := by
  cases b
  · simp only [guard,Bool.false_eq_true,if_false,h (-21) (by decide) (by decide),
      h (-19) (by decide) (by decide),h (-15) (by decide) (by decide),
      h (-12) (by decide) (by decide),h (-10) (by decide) (by decide),
      h (-9) (by decide) (by decide),h 1 (by decide) (by decide)]
  simp only [guard,if_true,h (-20) (by decide) (by decide),
    h (-18) (by decide) (by decide),h (-16) (by decide) (by decide),
    h (-15) (by decide) (by decide),h (-14) (by decide) (by decide),
    h (-12) (by decide) (by decide),h (-1) (by decide) (by decide)]

theorem phase (t : Nat) (b : Bool) : guard (frame seed t) b=true ↔ t%512=offset b := by
  have d (i : Int) (l : -21≤i) (u : i≤3) :
      frame seed t i=unpack (evolved (t%512) base) i := by
    have p := rays.right 6 (t%512) (t/512) (j:=i) (by rw [Serial.positions.1];omega)
    rw [show t%512+8*2^6*(t/512)=t by omega] at p
    have f := row (t%512) (i+21).toNat (by omega)
    rw [show (-21:Int)+↑(i+21).toNat=i by omega] at f
    exact p.trans f
  rw [same_guard d,masks _ (by omega),decide_eq_true_iff]

def result (x : Row) (b : Bool) :=
  if b then Serial.high x
  else Serial.carry (Serial.high x) (x (-22)) (x (-23)) (Serial.middle x)

theorem output (m : Nat) (b : Bool) :
    frame seed (512*m+offset b) (-29)=result (Serial.tick m) b := by
  rw [Ruler.add]
  cases b
  · exact (Serial.serial m).2.1.trans
      (congrArg (Serial.carry (Serial.high (Serial.tick m)) (Serial.tick m (-22))
        (Serial.tick m (-23))) (Serial.serial m).1)
  exact (Serial.read m).2.2

theorem detects (t : Nat) (b : Bool) :
    flag (frame seed t) b=true ↔ ∃ m,t=512*m+offset b ∧ result (Serial.tick m) b=true := by
  rw [flag,Bool.and_eq_true,phase]
  constructor
  · rintro ⟨p,q⟩
    have e : t=512*(t/512)+offset b := by omega
    exact ⟨t/512,e,(output _ _).symm.trans (by rw [←e];exact q)⟩
  rintro ⟨m,rfl,h⟩
  exact ⟨by have : offset b<512 := by cases b <;> decide
            omega,(output m b).trans h⟩

end Rule30.Grid.DelayWord.Five.Clock
