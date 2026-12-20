import Rule30.TrackSpoolQuotientDelayPaceChargeRollCheck

/-!
Two additional sites next to the conditional receiver. Before the
first write their phase depends only on the public source length.
A 4352-tick cycle carries the next two bits to the local interface.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Roll
open Order (Word binary)
open HiddenTile (Strip tick)
open HiddenFollow.Phase (eff)
open LampStop.Octave.Half (parity)
open LampStop.Octave.Half.Band (Idle)
open Queue (baseTime outTime)
open Ruler (frame)
set_option maxHeartbeats 4000000

def pre (n : Nat) := (4352-(146+68*baseTime n)%4352)%4352
def west (n i : Nat) := eff (layer (pre n+i))
def reserve (x : Row) (j : Int) (n : Nat) : Row := fun i =>
  if port j-3≤i ∧ i<port j-1 then
    (layer (pre n)).testBit (i-(port j-3)).toNat else x i
def load (x : Row) (j : Int) (b : Bool) (w : Word) :=
  Queue.load (reserve x j w.length) j b w

theorem outside (x : Row) (j : Int) (b : Bool) (w : Word) :
    (∀i,i<port j-3 → load x j b w i=x i) ∧
    ∀i,top j (Queue.data b w)+2521≤i → load x j b w i=false := by
  have e := exterior (reserve x j w.length) j (Queue.data b w)
  refine ⟨?_,e.2⟩
  intro i l
  rw [load,Queue.load,e.1 _ (by omega),reserve,if_neg (by omega)]

theorem steady (n i : Nat) :
    layer (pre n+i)<8 ∧ eff (layer (pre n+i))=west n i ∧
    ∀p : Fin 4,eff p.val=drive (baseTime n) i →
      tick (2^3*p.val+layer (pre n+i))%2^3=layer (pre n+(i+1)) := by
  have q : ∀t,layer t=layer (t%4352) := by intro t;rw [layer,layer,Nat.mod_mod]
  have f : edge ((pre n+i)%4352)=drive (baseTime n) i := by
    rw [drive,edge,edge,
      show (pre n+i)%4352%1088=(offset (baseTime n)+i)%1088 by unfold pre offset;omega]
  have h := checked ⟨(pre n+i)%4352,by omega⟩
  dsimp only at h
  rw [←q,f,q ((pre n+i)%4352+1),
    show ((pre n+i)%4352+1)%4352=(pre n+(i+1))%4352 by omega,←q] at h
  exact ⟨h.1,rfl,h.2.2⟩

theorem initial (x : Row) (j : Int) (b : Bool) (w : Word) :
    Strip (load x j b w) (port j-↑(3:Nat)) 3 (layer (pre w.length+0)) := by
  let y := reserve x j w.length
  have e := exterior y j (Queue.data b w)
  intro i l
  rw [Nat.add_zero]
  by_cases h : i<2
  · rw [load,Queue.load,e.1 _ (by omega)]
    unfold y
    rw [reserve,if_pos (by omega),
      show (port j-↑(3:Nat)+↑i-(port j-3)).toNat=i by omega]
  have z := checked ⟨pre w.length,by unfold pre;omega⟩
  dsimp only at z
  have a := (Halve.exterior (prep y (j-164) (age (Queue.data b w))) j (Queue.data b w)).1
  rw [load,Queue.load,board,show i=2 by omega,a _ (by unfold port;omega),
    prep,if_pos (by unfold port;omega),(Queue.stable b w).1,z.2.1,
    rail,rail,show offset (baseTime w.length)%2176=pre w.length%2176 by
      unfold offset pre;omega]

theorem reach (b d : Bool) (w : Word) :
    layer (pre (d::w).length+outTime b (d::w))=slot b d (parity (binary w)) := by
  let t := binary w
  have e : (parity t).toNat=t%2 := by
    unfold parity
    by_cases h : t%2=1
    · rw [decide_eq_true h,Bool.toNat_true,h]
    rw [decide_eq_false h,Bool.toNat_false];omega
  rw [←(visit b d (parity t)).1,layer,layer]
  have r : (pre (d::w).length+outTime b (d::w))%4352=
      (1088*(2*(parity t).toNat+d.toNat)+wait b)%4352 := by
    rw [e,pre,outTime,date,written,Order.binary,wait]
    unfold t
    omega
  rw [r]

theorem receive (x : Row) (j : Int) (b d : Bool) (w : Word) :
    let y := load x j b (d::w)
    let r := outTime b (d::w)
    Strip (frame y r) (port j-3) 3 (slot b d (parity (binary w))) := by
  have a := (Queue.contact (reserve x j (d::w).length) j b (d::w)).2.1.1
  have f := (LampStop.Octave.Half.Band.idle
    (vAt:=fun i => layer (pre (d::w).length+i))
    (c:=west (d::w).length) (by decide)
    (steady (d::w).length) (initial x j b (d::w)) a).1
  rw [reach] at f
  exact f

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Roll
