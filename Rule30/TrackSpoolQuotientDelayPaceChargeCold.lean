import Rule30.TrackSpoolQuotientDelayPaceChargeCheck
import Rule30.TrackSpoolQuotientDelayPaceChargeWide

/-!
The conditional plate runs on a cycle of 1088 ticks. One additional
western cell toggles on each full turn. The initial phase depends
only on the public base time. No part of the initial preparation
depends on the unknown quotient or the extracted head.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge
open HiddenTile (Strip tick)
open HiddenFollow.Phase (eff)
open LampStop.Octave.Half (clock)
open LampStop.Octave.Half.Band (Idle Pair)
open Ruler (frame)
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1600

def offset (A : Nat) := (2176-(146+68*A)%2176)%2176
def drive (A t : Nat) := edge (offset A+t)
def atTime (A q : Nat) := 146+68*(A+16*q)
def prep (x : Row) (j : Int) (A : Nat) : Row := fun i =>
  if i=j-549 then rail (offset A) else
  if j-548≤i ∧ i<j then (layer (offset A)).testBit (i-(j-548)).toNat else x i

variable {x y : Row} {j : Int} {A q t : Nat}

theorem cycle (i : Nat) : layer (i%1088)=layer i ∧ edge (i%1088)=edge i := by
  rw [layer,layer,edge,edge,begin,begin,show i%1088/34%32=i/34%32 by omega,
    show i%1088%34=i%34 by omega,Nat.mod_mod]
  exact ⟨rfl,rfl⟩

theorem stable (A i : Nat) :
    layer (offset A+i)<2^548 ∧ eff (layer (offset A+i))=drive A i ∧
    ∀r : Fin 4,eff r.val=clock i →
      tick (2^548*r.val+layer (offset A+i))%2^548=layer (offset A+(i+1)) := by
  let s := offset A+i
  have h := spin ⟨s%1088,by omega⟩
  dsimp only at h
  rw [(cycle s).1,(cycle s).2,←(cycle (s%1088+1)).1,
    show (s%1088+1)%1088=(s+1)%1088 by omega,(cycle (s+1)).1,
    show clock (146+s%1088)=clock i by
      rw [clock,clock,show (146+s%1088)%68=i%68 by unfold s offset;omega]] at h
  rw [←Nat.add_assoc]
  exact h

theorem arrived (A q : Nat) : (offset A+atTime A q)%2176=1088*(q%2) := by
  unfold offset atTime
  omega

theorem aligned (A q i : Nat) : drive A (atTime A q+i)=edge i := by
  have h := arrived A q
  rw [drive,edge,edge,show (offset A+(atTime A q+i))%1088=i%1088 by omega]

theorem stocked (w : ∀i,i<j → y i=prep x j A i)
    (h : Idle clock y j (atTime A q)) :
    Strip (frame y (atTime A q)) (j-548) 548 plate ∧
    Idle (drive A) y (j-548) (atTime A q) ∧ y (j-548-1)=rail (offset A) := by
  have start : Strip y (j-↑(548:Nat)) 548 (layer (offset A+0)) := by
    intro i l
    rw [w _ (by omega),prep,if_neg (by omega),if_pos (by omega),
      show (j-↑(548:Nat)+↑i-(j-548)).toNat=i by omega,Nat.add_zero]
  obtain ⟨d,g⟩ := LampStop.Octave.Half.Band.idle (by decide) (stable A) start h
  have e := arrived A q
  rw [←(cycle (offset A+atTime A q)).1,
    show (offset A+atTime A q)%1088=0 by omega,base.1] at d
  refine ⟨d,g,?_⟩
  rw [w _ (by omega),prep,if_pos (by omega)]

theorem move (i : Nat) :
    rail (i+1)=(rail i ^^ (edge i).testBit 1) := by
  have h := track ⟨i%2176,by omega⟩
  dsimp only [rail,edge] at h ⊢
  rw [Nat.mod_mod,show (i%2176+1)%2176=(i+1)%2176 by omega,
    show i%2176%1088=i%1088 by omega] at h
  exact h

theorem pairBit {c : Nat → Nat} (h : Pair c x j t) :
    (x j || x (j+1))=(c t).testBit 1 := by
  obtain ⟨d,u,f⟩ := h.small
  have g := u 0 (by decide)
  have k := u 1 (by decide)
  simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at g k
  rw [g,k,←f]
  exact (by decide : ∀z : Fin 4,(z.val.testBit 0 || z.val.testBit 1)=(eff z.val).testBit 1) d

theorem outer (a : x (j-1)=rail (offset A)) (h : Idle (drive A) x j t) :
    frame x t (j-1)=rail (offset A+t) := by
  induction t with
  | zero => rwa [Ruler.origin]
  | succ t ih =>
    rw [HiddenTile.advance,localRule,show j-1+1=j by omega,show j-1+2=j+1 by omega,
      ih (fun i l => h i (by omega)),pairBit (h t (by omega)),←Nat.add_assoc,move,drive]

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge
