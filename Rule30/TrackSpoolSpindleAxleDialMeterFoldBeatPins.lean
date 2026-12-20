import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatRun

/-!
The read, trit, release line, and the two writes all use literal
Rule 30 cells. For a pending visit the two writes become both inputs
to the next visit. The last visit either continues or negates.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
open Ruler (frame)
open Packet (Has trit agree evolve)
open Weighted (chunk)
open Parity (endMark hit)
set_option maxHeartbeats 500000
set_option Elab.async false
set_option maxRecDepth 1200

def initial (x : Row) (j : Int) : Pair := (x (j-196),x (j-195))
def output (x : Row) (j : Int) : Pair := (frame x 45 (j-196),frame x 44 (j-195))
def pulse (p b : Bool) := trit.state (key p) ^^^ (49152*b.toNat)
def apply (s : Pair) (b : Bool) := if b then neg s else dec s
def packet (x : Row) (j : Int) (p b : Bool) :=
  Has (frame x 35) (j-195) 16 (pulse p b)
def Access (x : Row) (j : Int) (s : Pair) (b : Bool) :=
  initial x j=s ∧ packet x j s.2 b ∧ frame x 41 (j-195)=s.2 ∧
    frame x 42 (j-193)=b ∧ output x j=apply s b
def raw (s : Pair) (l v : Bool) := Plan.Packed.join 1 52 (pack s.2 s) (Parity.phase l v)

theorem table : ∀h p l v : Bool,
    let s : Pair := (h,p)
    let b := Parity.live l v
    let w := raw s l v
    let r := chunk 68 w 11
    let u := chunk 68 w 13
    let g := chunk 68 w 14
    21≤r.1 ∧ agree 16 (evolve r.2 2 >>> 1) (pulse p b)=true ∧
    6≤u.1 ∧ (evolve u.2 2).testBit 1=p ∧
    7≤g.1 ∧ g.2.testBit 3=b ∧
    (evolve g.2 3).testBit 0=(apply s b).1 ∧
    (evolve g.2 2).testBit 1=(apply s b).2 ∧
    (evolve (g.2 ^^^ 8) 2).testBit 1=(!(apply s b).2) := by decide +kernel

variable {x : Row} {j : Int} {n k : Nat} {a l v : Bool} {s : Pair}

theorem Stored.initial (w : Stored x j a s) : Beat.initial x j=s := by
  have q : ∀a h p : Bool,(pack a (h,p)).testBit 0=h ∧
    (pack a (h,p)).testBit 1=p := by decide +kernel
  obtain ⟨u,z⟩ := q a s.1 s.2
  rw [w 0 (by decide),show j-196+↑(0:Nat)=j-196 by omega] at u
  rw [w 1 (by decide),show j-196+↑(1:Nat)=j-195 by omega] at z
  exact Prod.ext u z

theorem Live.ready (h : Live x j n v s) (a : k≤n) :
    Has (frame x (readAt k)) (j-196) 68 (raw (runFrom s k) (endMark k n) v) := by
  have g := h.read a
  unfold Stored at g
  refine g.append (m:=16) (b:=Parity.phase (endMark k n) v) ?_
  rw [show j-196+↑(52:Nat)=j-144 by omega,Parity.phase,endMark]
  split
  next z =>
    rw [decide_eq_true_eq] at z
    subst k
    exact h.1.output
  next z =>
    rw [decide_eq_true_eq] at z
    exact h.1.before (by omega)

theorem operation {y : Row} (b0 : initial y j=s) (f : Has y (j-196) 68 (raw s l v)) :
    Access y j s (Parity.live l v) := by
  obtain ⟨r,u,z,t,c,b,m,d,_⟩ := table s.1 s.2 l v
  have p := Dial.advance (b:=17) (clip f 11 (Nat.lt_of_lt_of_le (by decide : 0<21) r)) 2 r
  have q := Dial.advance (b:=2) (clip f 13 (Nat.lt_of_lt_of_le (by decide : 0<6) z)) 2 z
  have g := clip f 14 (Nat.lt_of_lt_of_le (by decide : 0<7) c)
  have w := Dial.advance (b:=1) g 3 c
  have o := Dial.advance (b:=2) g 2 (Nat.le_trans (by decide : 2+2*2≤7) c)
  rw [←Ruler.add,show 3*11+2=35 by rfl] at p
  rw [←Ruler.add,show 3*13+2=41 by rfl] at q
  rw [←Ruler.add,show 3*14+3=45 by rfl] at w
  rw [←Ruler.add,show 3*14+2=44 by rfl] at o
  rw [show 3*14=42 by rfl] at g
  rw [q 1 (by decide),show j-196+↑(1:Nat)=j-195 by omega] at t
  rw [g 3 (Nat.lt_of_lt_of_le (by decide : 3<7) c),show j-196+↑(3:Nat)=j-193 by omega] at b
  rw [w 0 (by decide),show j-196+↑(0:Nat)=j-196 by omega] at m
  rw [o 1 (by decide),show j-196+↑(1:Nat)=j-195 by omega] at d
  refine ⟨b0,?_,t,b,Prod.ext m d⟩
  have y' : Has (frame y 35) (j-195) 16
      (evolve (chunk 68 (raw s l v) 11).2 2 >>> 1) := by
    intro i g
    rw [Nat.testBit_shiftRight,p _ (by omega),show j-196+↑(1+i:Nat)=j-195+↑i by omega]
  exact y'.replace (Nat.le_refl _) u

theorem Live.access (h : Live x j n v s) (a : k≤n) :
    Access (frame x (readAt k)) j (runFrom s k) (hit k n v) :=
  operation (h.read a).initial (h.ready a)

theorem Live.recur (h : Live x j n v s) (a : k<n) :
    let y := frame x (readAt k)
    let z := frame x (readAt (k+1))
    Has (frame y 35) (j-195) 16 (trit.state (key (runFrom s k).2)) ∧
    output y j=dec (initial y j) ∧ initial z j=output y j := by
  obtain ⟨f,g,_,_,w⟩ := h.access (Nat.le_of_lt a)
  have b : hit k n v=false := by simp [hit,Parity.live,endMark,Nat.ne_of_lt a]
  rw [b,apply,if_neg (by decide)] at w
  rw [b,packet,pulse,Bool.toNat_false,Nat.mul_zero,Nat.xor_zero] at g
  exact ⟨g,by rw [f,w],by rw [(h.read a).initial,w];rfl⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
