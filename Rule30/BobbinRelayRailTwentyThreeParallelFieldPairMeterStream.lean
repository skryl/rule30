import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterRead
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeWaves

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An infinite stream of signed commands. Each word is unmodified in phase zero. At time zero the same words appear in phase two, after exactly the two scans at the start of the common launcher.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Meter

abbrev Program := Nat → Key

def fields (a : Program) (j k : Nat) : Tape := fun r =>
  Wake.field k (a (j+r/1854)).word empty (r%1854)

def feed (a : Program) (j : Nat) := fields a j 0
def board (a : Program) (p : Bits) := seed p (feed a 0)

variable {x s : Tape} {n i j k : Nat} {p : Bits} {a : Program}

private theorem localFields (k : Nat) (w : List Bool) (s t : Tape) :
    ∀r<width w,Wake.field k w s r=Wake.field k w t r := by
  induction w with
  | nil => simp [width]
  | cons b w ih =>
    intro r l
    rw [width] at l
    rw [Wake.field,Wake.field,Rec.concat,Rec.concat]
    split
    · rfl
    exact ih _ (by omega)

theorem peel (a : Program) (j k : Nat) :
    fields a j k=Wake.field k (a j).word (fields a (j+1) k) := by
  funext r
  by_cases l : r<1854
  · rw [fields,Nat.div_eq_of_lt l,Nat.add_zero,Nat.mod_eq_of_lt l]
    exact localFields _ _ _ _ _ (by rw [Key.footprint];exact l)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1854≤r)
  have f := congrFun (Wake.tail (a j).word k (fields a (j+1) k)) i
  rw [Key.footprint,drop] at f
  rw [f,fields,fields,show j+(1854+i)/1854=j+1+i/1854 by omega,
    show (1854+i)%1854=i%1854 by omega]

theorem expose (a : Program) (j : Nat) :
    feed a j=prefixTape (a j).word (feed a (j+1)) := by
  rw [feed,peel,Wake.rawField]
  rfl

theorem stable (a : Program) (j : Nat) : Stable (feed a j) := by
  unfold Stable
  funext i
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rw [expose a j,passiveAll]
    by_cases h : i<1854
    · exact Field.early _ _ _ _ (by rw [Key.footprint];exact h)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1854≤i)
    rw [←(a j).footprint,late,late]
    exact ih _ (by omega) _

theorem ready (a : Program) (j : Nat) : feed a j=(a j).load (feed a (j+1)) := by
  have eq : ∀k,reserve k (feed a (j+1))=feed a (j+1) := by
    intro k
    have h := Repeat.unpacked (stack k) (feed a (j+1))
    rw [stack,Field.cycle (stable a (j+1))] at h
    exact h
  rw [Key.load,eq,←expose]

theorem sent (a : Program) (j k : Nat) :
    send (Wake.phase k) (fields a j k)=fields a j (k+1) := by
  funext i
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rw [peel a j k,Wake.slide,peel a j (k+1)]
    by_cases h : i<1854
    · exact localFields _ _ _ _ _ (by rw [Key.footprint];exact h)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1854≤i)
    change drop (Wake.field _ _ _) 1854 r=drop (Wake.field _ _ _) 1854 r
    rw [←(a j).footprint,Wake.tail,Wake.tail]
    exact ih _ (by omega) _

theorem literal (a : Program) (p : Bits) : drop (board a p) 108=fields a 0 2 := by
  have h := Repeat.unpacked (stack 5) (feed a 0)
  rw [stack,Field.cycle (stable a 0)] at h
  have t : reserve 5 (feed a 0)=feed a 0 := h
  rw [board,seed,Machine.Fixed.supply,
    show 108=16+(8+84) from rfl,Rec.split,Rec.tail,Machine.Fixed.preload,
    Rec.split,bootLoad,Rec.tail,t,←Wake.rawField]
  change drop (send _ (send _ (Wake.field 0 (false::parse "00000") (feed a 0)))) (14+70)=_
  rw [Rec.split,Wake.shift,Wake.field,show 14=extent false from rfl,Wake.step,Wake.slide]
  have e := Wake.eat 1 (parse "00000") (send (Wake.phase 0) (feed a 0))
  rw [show width (parse "00000")=70 from rfl] at e
  rw [e _ (by decide),feed,sent,sent]

theorem periodic (a : Program) (p : Bits) (j m : Nat)
    (h : ∀u≥j, a (u+m)=a u) :
    Repeats (board a p) (108+1854*j) (1854*m) := by
  intro i l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 108≤i by omega)
  rw [Nat.add_assoc]
  change drop (board a p) 108 (r+1854*m)=drop (board a p) 108 r
  rw [literal]
  simp only [fields,Nat.zero_add]
  rw [Nat.add_mul_div_left _ _ (by decide : 0<1854),Nat.add_mul_mod_self_left,h _ (by omega)]

theorem independent (a : Program) (p : Bits) (r : Nat) :
    board a p r=if r=9 then p.2 else if r=18 then p.1 else board a (false,false) r :=
  pins p _ r

end Meter

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
