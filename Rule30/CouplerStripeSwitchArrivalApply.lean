import Rule30.CouplerStripeSwitchArrivalProgram
import Rule30.CouplerStripeSwitchTripleNext

/-! At an absolute position the old target and later memory
output occupy the very same site, two ticks apart. -/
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

variable {a : Program} {m : Input} {n t : Nat} {j : Int} {b z : Bool} {r : Bool × Bool}

theorem Leading.act (h : Leading a n m) (p : offset n+283-↑t=j)
    (c : Contact m t b)
    (u : (ray (field m) (t+1) 283,ray (field m) (t+1) 284)=r)
    (v : ray (field m) (t+2) 285=evaluate r (ray (field m) (t+1) 285))
    (w : ray (field m) (t+2) 285=z) :
    Act (sheet a) t j (code m) b r z := by
  have x := h.trace t 281 (by decide)
  have y := h.trace t 282 (by decide)
  have q := h.trace t 283 (by decide)
  have l := h.trace t 284 (by decide)
  have d := h.trace (t+1) 283 (by decide)
  have e := h.trace (t+1) 284 (by decide)
  have f := h.trace (t+1) 285 (by decide)
  have g := h.trace (t+2) 285 (by decide)
  rw [show offset n+281-↑t=j-2 by omega] at x
  rw [show offset n+282-↑t=j-1 by omega] at y
  rw [p] at q
  rw [show offset n+284-↑t=j+1 by omega] at l
  rw [show offset n+283-↑(t+1:Nat)=j-1 by omega] at d
  rw [show offset n+284-↑(t+1:Nat)=j by omega] at e
  rw [show offset n+285-↑(t+1:Nat)=j+1 by omega] at f
  rw [show offset n+285-↑(t+2:Nat)=j by omega] at g
  exact ⟨by rw [x,y,c.issue],q.trans c.value,l.trans c.clear,
    by rw [d,c.write.1,Triple.decode],by rw [d,e,u],by rw [g,f,v],g.trans w⟩

theorem Leading.contact (h : Leading a n m) :
    Act (sheet a) (date n) (-325) (code m) (!prior m) (after m) (!(A m || B m)) := by
  let k := 22+70*n
  have z : date n=300+14*k := by unfold date k;omega
  rw [z]
  obtain ⟨_,_,d,e⟩ := Triple.outputs m k
  exact h.act (by unfold k offset;omega) (Triple.contacts m k).2
    (by rw [d,e];rfl) (Triple.acts m k).2.1 (Triple.restored m k).2

theorem Leading.opposite (h : Leading a n m) :
    Act (sheet a) (date n+10) (-335) (code m) (prior m) (before m) (!(A m || B m)) := by
  let k := 23+70*n
  have z : date n+10=296+14*k := by unfold date k;omega
  rw [z]
  obtain ⟨d,e,_⟩ := Triple.outputs m k
  exact h.act (by unfold k offset;omega) (Triple.contacts m k).1
    (by rw [d,e];rfl) (Triple.acts m k).1 (Triple.restored m k).1

end Rule30.WriteChain.Switch.Arrival
