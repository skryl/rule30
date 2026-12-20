import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadFrontier

/-!
A constant 29-pulse transfer. The successive widths are lower bounds
on actual determined cells. Different proofs of the bound can split
the very same physical word at different positions.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
open Commands (Op)
open Carrier (ray)
open Packet (Has)
open Plan.Packed (join)
set_option maxRecDepth 8200
set_option maxHeartbeats 3200000

def path := Register.pulses "33332033122122021310031233312"
def branch (r : Reg) : Book := match r.lo,r.hi with
  | false,false => [
    (Register.pulses "333",12,0x50e),
    (Register.pulses "32",14,0x13ff),
    (Register.pulses "03",16,0x1808),
    (Register.pulses "312",18,0x1dbe1),
    (Register.pulses "2122021310031233312",27,0x18c0249)]
  | true,false => [
    (Register.pulses "333",12,0x744),
    (Register.pulses "320331",16,0x7f3f),
    (Register.pulses "22122021310031233312",28,0xcc0249)]
  | false,true => [
    (Register.pulses "333",13,0xf0e),
    (Register.pulses "320331221220213100",23,0x2c39f3),
    (Register.pulses "31",25,0xefcc99),
    (Register.pulses "233312",29,0xd6c0249)]
  | true,true => [
    (Register.pulses "333320331",17,0xdf3f),
    (Register.pulses "22122021310031233312",29,0x196c0249)]

def source (r : Reg) : Span := (10,240+10*r.lo.toNat+512*r.hi.toNat)
def place (r : Reg) : Span := match r.lo,r.hi with
  | false,false => (27,0x18c0249)
  | true,false => (28,0xcc0249)
  | false,true => (29,0xd6c0249)
  | true,true => (29,0x196c0249)

theorem correct (r : Reg) :
    script (branch r)=path ∧ check (branch r) (source r) (place r) := by
  obtain ⟨l,h⟩ := r
  cases l <;> cases h <;> decide +kernel

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {r : Reg}

theorem fromSlot (g : Slot x t j p r) : Known x t (j+6) (source r) := by
  have a := g.panel
  simp only [sample,read8,read4,pad,Prod.mk.injEq] at a
  rcases a with ⟨⟨⟨a,b,c,d⟩,e,f,h,i⟩,⟨u,v,_⟩,_⟩
  simp only [Int.add_assoc] at a b c d e f h i u v
  intro k l
  change k < 10 at l
  have z : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  obtain ⟨A,B⟩ := r
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Int.add_assoc] <;> cases A <;> cases B <;>
      first | exact a.symm | exact b.symm | exact c.symm | exact d.symm |
        exact e.symm | exact f.symm | exact h.symm | exact i.symm | exact u.symm | exact v.symm

theorem travel (g : Slot x t j (lower 3 (cat path p)) r) :
    Sends x (t+29) (j+6) p ∧ Known x (t+29) (j+6) (place r) := by
  have a : Starts path := by intro q; exact ⟨rfl,rfl,rfl⟩
  have l : read8 x t j=low r.lo := congrArg Prod.fst g.data
  obtain ⟨k,b⟩ := openLane (p:=p) a g.stream l
  refine ⟨b,?_⟩
  have u : Sends x t (j+6) (cat (script (branch r)) p) := by
    rw [(correct r).1]
    let z := cat path p
    have f : port x t (j+2)=D (D z) 0 := by
      rw [port,show j+2-1=j+1 by omega]
      exact Prod.ext (congrArg (fun q:Panel=>q.1.1.1) g.data)
        (congrArg (fun q:Panel=>q.1.1.2.1) g.data)
    have h : port x t (j+2+2)=D z 0 := by
      rw [show j+2+2=j+4 by omega,nextPair]
      exact congrArg (fun q:Panel=>pair q.1.1) g.data
    have w : port x t (j+2+2+2)=z 0 := by
      rw [port,show j+2+2+2-1=j+4+1 by omega,show j+2+2+2=j+4+2 by omega]
      exact Prod.ext (congrArg (fun q:Panel=>q.1.2.1) g.data)
        (congrArg (fun q:Panel=>q.1.2.2.1) g.data)
    have s : Sends x t j (D (D (D z))) := g.stream
    rw [show j+6=j+2+2+2 by omega]
    exact ((s.move f).move h).move w
  have z := certify (fromSlot g) u (correct r).2
  rw [(correct r).1] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
