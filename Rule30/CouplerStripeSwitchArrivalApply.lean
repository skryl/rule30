import Rule30.CouplerStripeSwitchArrivalPosition
import Rule30.CouplerStripeSwitchTripleNext

/-! The old target and the result of the subsequent memory
operation occupy the same physical site two ticks apart. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Triple (field A B code prior instruction evaluate Contact before after)

structure Act (x : Row) (t : Nat) (j : Int) (p : Bool × Bool) (q : Bool)
    (r : Bool × Bool) (z : Bool) : Prop where
  command : (Rule30.run x t (j-2),Rule30.run x t (j-1))=p
  old : Rule30.run x t j=q
  low : Rule30.run x t (j+1)=false
  answer : Rule30.run x (t+1) (j-1)=evaluate p q
  next : (Rule30.run x (t+1) (j-1),Rule30.run x (t+1) j)=r
  use : Rule30.run x (t+2) j=evaluate r (Rule30.run x (t+1) (j+1))
  result : Rule30.run x (t+2) j=z

variable {a : Program} {m : Input} {n t : Nat} {d : Bool} {j : Int} {b z : Bool} {r : Bool × Bool}

theorem Leading.act (h : Leading a n m d) (p : ↑(origin n d)+283-↑t=j)
    (c : Contact m (phase d+t) b)
    (u : (ray (field m) (phase d+t+1) 283,ray (field m) (phase d+t+1) 284)=r)
    (v : ray (field m) (phase d+t+2) 285=evaluate r (ray (field m) (phase d+t+1) 285))
    (w : ray (field m) (phase d+t+2) 285=z) :
    Act (sheet a) t j (code m) b r z := by
  have x := h.trace t 281 (by decide)
  have y := h.trace t 282 (by decide)
  have q := h.trace t 283 (by decide)
  have l := h.trace t 284 (by decide)
  have z1 := h.trace (t+1) 283 (by decide)
  have e := h.trace (t+1) 284 (by decide)
  have f := h.trace (t+1) 285 (by decide)
  have g := h.trace (t+2) 285 (by decide)
  rw [show ↑(origin n d)+281-↑t=j-2 by omega] at x
  rw [show ↑(origin n d)+282-↑t=j-1 by omega] at y
  rw [p] at q
  rw [show ↑(origin n d)+284-↑t=j+1 by omega] at l
  rw [show ↑(origin n d)+283-↑(t+1:Nat)=j-1 by omega] at z1
  rw [show ↑(origin n d)+284-↑(t+1:Nat)=j by omega] at e
  rw [show ↑(origin n d)+285-↑(t+1:Nat)=j+1 by omega] at f
  rw [show ↑(origin n d)+285-↑(t+2:Nat)=j by omega] at g
  rw [←Nat.add_assoc (phase d)] at z1 e f g
  exact ⟨by rw [x,y,c.issue],q.trans c.value,l.trans c.clear,
    by rw [z1,c.write.1,Triple.decode],by rw [z1,e,u],by rw [g,f,v],g.trans w⟩


theorem Leading.low (h : Leading a n m d) (p : ↑(origin n d)+283-↑t=j)
    {k : Nat} (l : phase d+t=296+14*k) :
    Act (sheet a) t j (code m) (prior m) (before m) (!(A m || B m)) := by
  apply h.act p <;> rw [l]
  · exact (Triple.contacts m k).1
  · obtain ⟨x,y,_⟩ := Triple.outputs m k
    rw [x,y]
    rfl
  · exact (Triple.acts m k).1
  exact (Triple.restored m k).1

theorem Leading.high (h : Leading a n m d) (p : ↑(origin n d)+283-↑t=j)
    {k : Nat} (l : phase d+t=300+14*k) :
    Act (sheet a) t j (code m) (!prior m) (after m) (!(A m || B m)) := by
  apply h.act p <;> rw [l]
  · exact (Triple.contacts m k).2
  · obtain ⟨_,_,x,y⟩ := Triple.outputs m k
    rw [x,y]
    rfl
  · exact (Triple.acts m k).2.1
  exact (Triple.restored m k).2

end Rule30.WriteChain.Switch.Arrival
