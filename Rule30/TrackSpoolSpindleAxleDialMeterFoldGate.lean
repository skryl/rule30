import Rule30.TrackSpoolSpindleAxleDialMeterFoldRun

/-!
The normalized physical trit acts on the adjacent directed counter.
Its raw payload bit controls two simultaneous XORs seven ticks later.
The high bit of the displayed binary pair also flips precisely when
the counter is in reverse mode with its low bit set.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
open Packet (Has agree evolve)
open Ruler (frame)
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800

def hi (p : Reg) := p.val.testBit 0
def lo (p : Reg) := p.val.testBit 1
def pack (h l m : Bool) := h.toNat+2*l.toNat+4*m.toNat
def write (p : Reg) (a : Bool) :=
  pack (hi p ^^ (lo p && !mode p)) (lo p ^^ a) (mode p ^^ a)
def flip (x : Row) (j : Int) : Row := fun i=>if i=j-136 then !x i else x i
def output (p : Reg) (b : Bool) := stamp p (word b)

theorem table : ∀p : Reg,∀b : Bool,
    let a := output p b
    let z := a ^^^ 2048
    agree 3 (evolve a 7) (write p (!b))=true ∧
    agree 3 (evolve z 7) (write p b)=true ∧
    (∀i : Fin 19,z.testBit i.val=if i.val=11 then !a.testBit i.val else a.testBit i.val) ∧
    (write p b).testBit 1=(!(write p (!b)).testBit 1) ∧
    (write p b).testBit 2=(!(write p (!b)).testBit 2) := by decide +kernel

theorem counter : ∀p : Reg,mode p=false →
    2*((write p true)%2)+((write p true)/2)%2=(val p+1)%4 ∧
      (write p true).testBit 2=true := by decide +kernel

variable {x : Row} {j : Int} {p : Reg} {n : Nat} {b : Bool}

theorem Show.gate (h : Show x j p (word b)) :
    Has (frame x 7) (j-147) 3 (write p (!b)) ∧
      Has (frame (flip x j) 7) (j-147) 3 (write p b) := by
  obtain ⟨a,g,r,_⟩ := table p b
  refine ⟨(Dial.advance (b:=3) h 7 (by decide)).replace (Nat.le_refl _) a,?_⟩
  have u : Has (flip x j) (j-147) 19 (output p b ^^^ 2048) := by
    intro i l
    rw [r ⟨i,l⟩,flip]
    have t : (output p b).testBit i=x (j-147+↑i) := h i l
    change (if i=11 then !(output p b).testBit i else (output p b).testBit i)=_
    rw [t]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega)]
  exact (Dial.advance (b:=3) u 7 (by decide)).replace (Nat.le_refl _) g

theorem Visit.gate (h : Visit x j p n b) :
    let y := frame x (poll n)
    let z := flip y j
    let q := state p n
    z (j-136)=(!y (j-136)) ∧ (∀i,i≠j-136 → z i=y i) ∧
    Has (frame x (poll n+7)) (j-147) 3 (write q (!b)) ∧
    Has (frame z 7) (j-147) 3 (write q b) ∧
    frame z 7 (j-146)=(!frame y 7 (j-146)) ∧
    frame z 7 (j-145)=(!frame y 7 (j-145)) := by
  have g := h.result (Nat.le_refl _)
  rw [if_pos rfl] at g
  obtain ⟨a,r⟩ := g.gate
  obtain ⟨_,_,_,i,k⟩ := table (state p n) b
  rw [r 1 (by decide),a 1 (by decide),show j-147+↑(1:Nat)=j-146 by omega] at i
  rw [r 2 (by decide),a 2 (by decide),show j-147+↑(2:Nat)=j-145 by omega] at k
  rw [Ruler.add]
  exact ⟨if_pos rfl,fun _ l=>if_neg l,a,r,i,k⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
