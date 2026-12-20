import Rule30.TrackSpoolQuotientDelayPaceTripleCheck
import Rule30.TrackSpoolQuotientDelayPaceChargeWide

/-!
The conditional plate runs on a cycle of 1088 ticks. Five western
cells complete their cycle in 8704 ticks. The initial phase depends
only on the public base time. No part of the initial preparation
depends on the unknown quotient or the extracted head.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Triple
open HiddenTile (Strip tick)
open HiddenFollow.Phase (eff)
open LampStop.Octave.Half (clock)
open LampStop.Octave.Half.Band (Idle Pair)
open Ruler (frame)
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1600

def offset (A : Nat) := (8704-(146+68*A)%8704)%8704
def drive (A t : Nat) := edge (offset A+t)
def atTime (A q : Nat) := 146+68*(A+16*q)
def prep (x : Row) (j : Int) (A : Nat) : Row := fun i =>
  if j-269≤i ∧ i<j-264 then (rail (offset A)).testBit (i-(j-269)).toNat else
  if j-264≤i ∧ i<j then (layer (offset A)).testBit (i-(j-264)).toNat else x i

variable {x y : Row} {j : Int} {A q t : Nat}

theorem cycle (i : Nat) : layer (i%1088)=layer i ∧ edge (i%1088)=edge i := by
  rw [layer,layer,edge,edge,begin,begin,show i%1088/34%32=i/34%32 by omega,
    show i%1088%34=i%34 by omega,Nat.mod_mod]
  exact ⟨rfl,rfl⟩

theorem stable (A i : Nat) :
    layer (offset A+i)<2^264 ∧ eff (layer (offset A+i))=drive A i ∧
    ∀r : Fin 4,eff r.val=clock i →
      tick (2^264*r.val+layer (offset A+i))%2^264=layer (offset A+(i+1)) := by
  let s := offset A+i
  have h := spin ⟨s%1088,by omega⟩
  dsimp only at h
  rw [(cycle s).1,(cycle s).2,←(cycle (s%1088+1)).1,
    show (s%1088+1)%1088=(s+1)%1088 by omega,(cycle (s+1)).1,
    show clock (146+s%1088)=clock i by
      rw [clock,clock,show (146+s%1088)%68=i%68 by unfold s offset;omega]] at h
  rw [←Nat.add_assoc]
  exact h

theorem arrived (A q : Nat) : (offset A+atTime A q)%8704=1088*(q%8) := by
  unfold offset atTime
  omega

theorem aligned (A q i : Nat) : drive A (atTime A q+i)=edge i := by
  have h := arrived A q
  rw [drive,edge,edge,show (offset A+(atTime A q+i))%1088=i%1088 by omega]

theorem stocked (w : ∀i,i<j → y i=prep x j A i)
    (h : Idle clock y j (atTime A q)) :
    Strip (frame y (atTime A q)) (j-264) 264 plate ∧
    Idle (drive A) y (j-264) (atTime A q) ∧ Strip y (j-264-↑(5:Nat)) 5 (rail (offset A+0)) := by
  have start : Strip y (j-↑(264:Nat)) 264 (layer (offset A+0)) := by
    intro i l
    rw [w _ (by omega),prep,if_neg (by omega),if_pos (by omega),
      show (j-↑(264:Nat)+↑i-(j-264)).toNat=i by omega,Nat.add_zero]
  obtain ⟨d,g⟩ := LampStop.Octave.Half.Band.idle (by decide) (stable A) start h
  have e := arrived A q
  rw [←(cycle (offset A+atTime A q)).1,
    show (offset A+atTime A q)%1088=0 by omega,base.1] at d
  refine ⟨d,g,?_⟩
  intro i l
  rw [w _ (by omega),prep,if_pos (by omega),Nat.add_zero,
    show (j-264-↑(5:Nat)+↑i-(j-269)).toNat=i by omega]

def west (A r : Nat) := eff (rail (offset A+r))

theorem steady (A i : Nat) :
    rail (offset A+i)<32 ∧ eff (rail (offset A+i))=west A i ∧
    ∀p : Fin 4,eff p.val=drive A i →
      tick (2^5*p.val+rail (offset A+i))%2^5=rail (offset A+(i+1)) := by
  have q : ∀t,rail t=rail (t%8704) := by intro t;rw [rail,rail,Nat.mod_mod]
  have f : edge ((offset A+i)%8704)=drive A i := by
    rw [drive,edge,edge,show (offset A+i)%8704%1088=(offset A+i)%1088 by omega]
  have h := track ⟨(offset A+i)%8704,by omega⟩
  dsimp only at h
  rw [←q,f,q ((offset A+i)%8704+1),
    show ((offset A+i)%8704+1)%8704=(offset A+(i+1))%8704 by omega,←q] at h
  exact ⟨h.1,rfl,h.2⟩

theorem extend (a : Strip x (j-↑(5:Nat)) 5 (rail (offset A+0)))
    (h : Idle (drive A) x j t) :
    Strip (frame x t) (j-5) 5 (rail (offset A+t)) :=
  (LampStop.Octave.Half.Band.idle (vAt:=fun i => rail (offset A+i))
    (c:=west A) (by decide) (steady A) a h).1

end Rule30.TrackSpool.Quotient.Delay.Pace.Triple
