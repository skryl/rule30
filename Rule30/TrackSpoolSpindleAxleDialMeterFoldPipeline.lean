import Rule30.TrackSpoolSpindleAxleDialMeterFoldStretch

/-!
The first signed value persists as a high timing digit through any
second command tape. Its generated Boolean result actually controls
that tape. No run-time decoder, second copy of the first operands or
input-dependent layout of the continuation is used.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
open Packet (Has trit)
open Bank (Boot)
open Ruler (frame)
open HiddenTile.Restart (Past)
set_option maxHeartbeats 1350000
set_option maxRecDepth 6700

def scale (p : Program) := 2^cells p
def port (T n : Nat) (p : Program) := site T (scale p) n-144
def date (T : Nat) (w : ListOf) (p : Program) (c : Bool) :=
  epoch T (scale p) w.length+poll (high (cells p) (count w c).toNat)
def pipeline (x : Row) (T : Nat) (w : ListOf) (p : Program) :=
  let m := scale p
  let j := site T m w.length
  board (mount x T (cap (chain m w))) (tape (j-144) p) j (epoch T m w.length)
def bound (T n : Nat) (p : Program) :=
  port T n p-↑(cells p)-306-3*↑(epoch T (scale p) n)
def Runs (x : Row) (T : Nat) (w : ListOf) (p : Program) (c : Bool) :=
  let r := port T w.length p
  let t := date T w p c
  let q := key (!(value w c))
  Past x (bound T w.length p) ∧
  Loaded (frame x t) (tape r p) r (cells p) (!(value w c)) ∧
  (∀u z,p=u++z → Has (frame x (t+time u q)) (r-↑(cells u)) 16 (trit.state (finish u q))) ∧
  Has (frame x (t+time p q)) (r-↑(cells p)) 16 (trit.state (finish p q))

variable {x : Row} {T L : Nat} {c : Bool} {w : ListOf}

theorem run (h : Boot x T L c) (d : 0≤count w c) (p : Program) :
    Runs (pipeline x T w p) T w p c := by
  obtain ⟨a,u⟩ := across h (scale p) w d
  obtain ⟨g,f⟩ := command p (count w c).toNat (Zero.pending u) a
  refine ⟨?_,g,?_,f⟩
  · exact background (exterior _ _) (by omega) (by omega) _
  intro v z l
  rw [Ruler.add _ (date _ _ _ _)]
  exact g.prefix (Nat.le_refl _) l

def low (w u : ListOf) (c : Bool) := count u (!(value w c))
def total (w u : ListOf) (c : Bool) :=
  8*↑(scale (plan u))*count w c+low w u c
def endAt (T : Nat) (w u : ListOf) (c : Bool) :=
  date T w (plan u) c+time (plan u) (key (!(value w c)))
def fixedTime (T : Nat) (w u : ListOf) :=
  epoch T (scale (plan u)) w.length+102+Zero.ticks u
def Both (x : Row) (T : Nat) (w u : ListOf) (c : Bool) :=
  let r := port T w.length (plan u)
  Runs x T w (plan u) c ∧
  (endAt T w u c:Int)=↑(fixedTime T w u)+12*total w u c ∧
  Has (frame x (endAt T w u c)) (Zero.slot r u) 16
    (trit.state (Ruler.pulse (!(value u (!(value w c))))))

theorem both (h : Boot x T L c) (d : 0≤count w c) (u : ListOf) :
    Both (pipeline x T w (plan u)) T w u c := by
  have z := run h d (plan u)
  obtain ⟨l,f,t⟩ := Zero.finalScore u (!(value w c))
  have r := z.2.2.2
  rw [f,l] at r
  refine ⟨z,?_,r⟩
  have g : (↑(high (cells (plan u)) (count w c).toNat):Int)=↑(scale (plan u))*count w c := by
    rw [high,scale,Int.natCast_mul,Int.toNat_of_nonneg d]
  rw [endAt,date,poll,Int.natCast_add,t,total,low,fixedTime,
    Int.mul_add 12,←Int.mul_assoc 12,←Int.mul_assoc 12,show (12:Int)*8=96 by decide,
    Int.mul_assoc 96,←g]
  omega

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
