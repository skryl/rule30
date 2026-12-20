import Rule30.TrackSpoolSpindleAxleDialMeterFoldScale

/-!
The 123-site initial receiver depends on its loaded value and the
fixed nominal time. Both the signed sum and the final Boolean
controller are generated after installation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
open Bank (Boot)
open Ruler (frame)
open Zero (Pending)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6700

def target (j : Int) (p : Reg) : Row := fun i=>
  (seed p).testBit (i-(j-147)).toNat
def prep (j : Int) (T : Nat) (p : Reg) :=
  Zero.rewind Zero.idle (j-24) T (target j p)
def place (x y : Row) (j : Int) (T : Nat) (p : Reg) : Row := fun i=>
  if i<j-147 then y i else if i<j-24 then prep j T p i else x i
def board (x y : Row) (T : Nat) (w : ListOf) (p : Reg) :=
  place (mount x T (cap (chain w))) y (site T w.length) (epoch T w.length) p

variable {j : Int} {x : Row} {T n L : Nat} {b : Bool}

theorem receive (h : Pending x j (T+wait n b) true) (a : 12∣T) (y : Row) (p : Reg) :
    Visit (frame (place x y j T p) T) j p n b := by
  let z : Row := fun i=>if i<j-24 then prep j T p i else x i
  have u := h.east (z:=z) (fun _ _=>if_neg (by omega))
  have c : Below (frame z T) (target j p) (j-24) := by
    apply Zero.restored (c:=Zero.idle) (fun _ l=>if_pos l)
    intro r l
    have g := Dial.advance (b:=2) (u.1 (r/12) (by omega)) (r%12) (by omega)
    rwa [←Ruler.add,show 12*(r/12)+r%12=r by omega] at g
  have v := Ruler.same (x:=place x y j T p) (y:=z) (a:=j-147)
    (fun _ l=>if_neg (by omega)) T
  refine ⟨?_,(u.wait a).east (fun _ _=>v _ (by omega))⟩
  intro i l
  rw [v _ (by omega),c _ (by omega),target,show (j-147+↑i-(j-147)).toNat=i by omega]

theorem launch (h : Boot x T L b) (y : Row) (w : ListOf) (d : 0≤count w b)
    (p : Reg) :
    Visit (frame (board x y T w p) (epoch T w.length))
      (site T w.length) p (count w b).toNat (value w b) := by
  obtain ⟨a,u⟩ := across h w d
  exact receive (Zero.pending u) a y p

theorem result (h : Boot x T L b) (y : Row) (w : ListOf) (d : 0≤count w b) (p : Reg) :
    let z := board x y T w p
    let j := site T w.length
    let u := epoch T w.length
    let c := (count w b).toNat
    let v := value w b
    (∀k,k≤c →
      Rule30.run z (u+poll k) (j-129+↑(u+poll k:Nat))=decide (k=c) ∧
      Rule30.run z (u+poll k) (j-136+↑(u+poll k:Nat))=(decide (k=c) && !v)) ∧
    Packet.Has (frame z (u+poll c)) (j-144) 16 (word v) ∧
    Packet.Has (frame z (u+poll c+7)) (j-147) 3 (write (state p c) (!v)) := by
  have u := launch h y w d p
  have g := u.live
  have f := u.gate.2.2.1
  rw [←Ruler.add] at g f
  dsimp only
  rw [Nat.add_assoc _ (poll _) 7]
  refine ⟨?_,g,f⟩
  intro k l
  have a := u.pins l
  rw [←Ruler.add] at a
  exact a

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold
