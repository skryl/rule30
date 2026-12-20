import Rule30.TrackSpoolSpindleAxleEngine

/-!
Two aspects of the same orbit. Every twenty-site step has a common
schedule repeating a raw copy of the selected letter, with a local
bit-to-bit dependency. The first changed sites of successively doubled
returns additionally execute actual carry steps with no fixed depth.
-/
namespace Rule30.TrackSpool.Spindle.Axle
open Ruler (frame Engine)
open HiddenTile (Strip)
set_option maxHeartbeats 950000
set_option maxRecDepth 4400

def cycle (j : Int) (L s : Nat) := Pulse.delay (width j L) (20*s)
def age (j : Int) (L s m : Nat) := 12*s+cycle j L s*m
def site (j : Int) (s : Nat) := j-20*↑s+5

variable {x : Row} {j : Int} {L : Nat} {b : Bool}

theorem Launch.pulse (h : Launch x j L b) (s m : Nat) :
    Strip (frame x (age j L s m)) (j-20*↑s) 16 (Packet.trit.state (Ruler.pulse b)) := by
  have a := Ruler.advance h.1 s
  intro i l
  have r := h.repeat (20*s) (12*s) m (-20*↑s+↑i) (by omega)
  rw [focus,focus,view,view,
    show j+(-20*↑s+↑i)=j-20*↑s+↑i by omega] at r
  rw [age,cycle,r,frame,
    show j-20*↑s+↑i+↑(12*s:Nat)=j+↑(12*s:Nat)-20*↑s+↑i by omega]
  exact (a.reg i l).symm

/-- Bit 5 is the complement of the selected letter. Its west neighbor
holds the selected letter one tick later. A single changed bit 5 changes
the latter in either direction, with all other cells left alone. -/
def Gate (y : Row) (p : Int) (d : Bool) :=
  y p=(!d) ∧ frame y 1 (p-1)=d ∧
  let z := Channel.flipAt y p
  z p=d ∧ (∀i,i≠p → z i=y i) ∧ frame z 1 (p-1)=(!d)

theorem Launch.gate (h : Launch x j L b) (s m : Nat) :
    Gate (frame x (age j L s m)) (site j s) b := by
  let y := frame x (age j L s m)
  let p := site j s
  have t := h.pulse s m
  have a : y (p-1)=true := by
    unfold y p site
    rw [show j-20*↑s+5-1=j-20*↑s+↑(4:Nat) by omega,t 4 (by decide)]
    cases b <;> rfl
  have c : y p=(!b) := by
    unfold y p site
    rw [show (5:Int)=↑(5:Nat) by omega,t 5 (by decide)]
    cases b <;> rfl
  have d : y (p+1)=false := by
    unfold y p site
    rw [show j-20*↑s+5+1=j-20*↑s+↑(6:Nat) by omega,t 6 (by decide)]
    cases b <;> rfl
  have single (w : Row) : frame w 1 (p-1)=(w (p-1) ^^ (w p || w (p+1))) := by
    rw [Watch.Four.Rail.single,show p-1+1=p by omega,show p-1+2=p+1 by omega]
  change Gate y p b
  simp only [Gate,single]
  simp [a,c,d,Channel.flipAt,show p-1≠p by omega,show p+1≠p by omega]

/-- Sample each source digit at its pulse encounter. Phase bias is
fixed across all visits of that digit. A later visit changes the next
digit iff the current raw source differs from that fixed bias. -/
theorem Launch.carry (h : Launch x j L b) (i m : Nat) :
    let e := h.engine
    let t := e.meet (e.tap i)
    let mask := e.bias i t ^^ b
    let y := frame x (e.spacing i*m+t)
    let z := frame x (e.spacing i*(m+1)+t)
    let src := j+e.fromSite i
    let dst := j+e.fromSite (i+1)
    dst<src ∧ src≤j-1-↑i ∧ y src=(b ^^ decide (m%2=1)) ∧
      z dst=(y dst ^^ (mask ^^ y src)) := by
  dsimp only
  let e := h.engine
  have p : e.fromSite i≤-1-↑i := by
    unfold Engine.fromSite Ruler.site
    have := e.distance i
    omega
  refine ⟨Int.add_lt_add_left (e.order i) j,by unfold e at p;omega,h.read i m,?_⟩
  let t := e.meet (e.tap i)
  have g := (e.carry i t m).2
  change frame (view x j) _ _=(frame (view x j) _ _ ^^
    (_ ^^ (frame (view x j) _ _ ^^ frame (view x j) _ _))) at g
  simp only [focus,view] at g
  have c : frame x t (j+e.fromSite i)=b := by simpa [t,e] using h.read i 0
  rw [c] at g
  rw [show e.toSite i=e.fromSite (i+1) by rfl] at g
  unfold t e at g
  rw [g]
  exact congrArg (frame x _ _ ^^ ·) ((by decide : ∀u v w : Bool,(u ^^ (v ^^ w))=((u ^^ w) ^^ v)) _ _ _)

end Rule30.TrackSpool.Spindle.Axle
