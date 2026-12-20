import Rule30.TrackSpoolSpindleAxleDialMeterCycleScale

/-!
Only a 30-site patch is required at initialization. Its bits depend
on the register, mode and nominal start age. Neither the pulse date
nor the true signed sum is needed. Any western continuation is legal.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
open Bank (Boot)
open Ruler (frame)
open Zero (Pending)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

def target (j : Int) (e : Bool) (p : Pair) : Row := fun i=>
  (seed e p).testBit (i-(j-54)).toNat
def prep (j : Int) (T : Nat) (e : Bool) (p : Pair) :=
  Zero.rewind Zero.idle (j-24) T (target j e p)
def place (x y : Row) (j : Int) (T : Nat) (e : Bool) (p : Pair) : Row := fun i=>
  if i<j-54 then y i else if i<j-24 then prep j T e p i else x i
def board (x y : Row) (T : Nat) (w : ListOf) (e : Bool) (p : Pair) :=
  place (mount x T (cap (chain w))) y (site T w.length) (epoch T w.length) e p

variable {j : Int} {x : Row} {T n L : Nat} {b : Bool}

theorem receive (h : Pending x j (T+192*n) b) (a : 12∣T) (y : Row) (e : Bool) (p : Pair) :
    Visit (frame (place x y j T e p) T) j b e p n := by
  let z : Row := fun i=>if i<j-24 then prep j T e p i else x i
  have u := h.east (z:=z) (fun _ _=>if_neg (by omega))
  have c : Below (frame z T) (target j e p) (j-24) := by
    apply Zero.restored (c:=Zero.idle) (fun _ l=>if_pos l)
    intro r l
    have g := Dial.advance (b:=2) (u.1 (r/12) (by omega)) (r%12) (by omega)
    rwa [←Ruler.add,show 12*(r/12)+r%12=r by omega] at g
  have v := Ruler.same (x:=place x y j T e p) (y:=z) (a:=j-54)
    (fun _ l=>if_neg (by omega)) T
  refine ⟨?_,(u.wait a).east (fun _ _=>v _ (by omega))⟩
  intro i l
  rw [v _ (by omega),c _ (by omega),target,show (j-54+↑i-(j-54)).toNat=i by omega]

theorem launch (h : Boot x T L b) (y : Row) (w : ListOf) (d : 0≤count w b)
    (e : Bool) (p : Pair) :
    Visit (frame (board x y T w e p) (epoch T w.length))
      (site T w.length) (value w b) e p (count w b).toNat := by
  obtain ⟨a,u⟩ := across h w d
  exact receive (Zero.pending u) a y e p

theorem exposed (h : Boot x T L b) (y : Row) (w : ListOf) (d : 0≤count w b)
    (e : Bool) (p : Pair) (k : Nat) (l : k≤(count w b).toNat) :
    let z := board x y T w e p
    let j := site T w.length
    let t := epoch T w.length+192*k
    let r := (count w b).toNat-k
    Visit (frame z t) j (value w b) e (state e p k) r ∧
    Show (frame z (t+29)) j e (state e p k) (Zero.bit r (value w b)) ∧
    Rule30.run z (t+29) (j-44+↑(t+29:Nat))=(e ^^ Zero.bit r (value w b)) ∧
    Data (frame z (t+36)) j (write (state e p k) (e ^^ Zero.bit r (value w b))) := by
  have u := (launch h y w d e p).epochs l
  rw [←Ruler.add] at u
  have g := u.expose
  rw [←Ruler.add] at g
  have a := g.raw.2.2
  rw [←Ruler.add,Nat.add_assoc,show 29+7=36 by rfl] at a
  exact ⟨u,g,g.raw.1,a⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
