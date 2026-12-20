import Rule30.TrackSpoolSpindleAxleStationFixed

/-!
Restart the proof at the actual launch row. No restriction on its
prehistory is needed for the arrival or for the quiet prefix after
launch. This permits a single-site intervention anywhere in the
earlier high serialization.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station
open Ruler (frame background)
open Quotient.Delay.Select (advance steps)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800

variable {x : Row} {L T n t : Nat} {b : Bool}

theorem arrival (g : Beats T) (h : Launch x 0 L b) (n i : Nat) (l : i≤10) :
    frame x (12*stepsTo T n+i) (point T n-↑(T+12*stepsTo T n+i:Nat))=strike b i := by
  have a := steps (precise h (stepsTo T n)) i (19-i) (by omega)
  rw [←Ruler.add,
    show -20*↑(stepsTo T n)-20+↑(19-i:Nat)=point T n-↑(T+12*stepsTo T n+i:Nat)
      by rw [location g];omega] at a
  exact a

private theorem cover {s u r : Nat}
    (h : u≤12*s+10) (a : r<u%12+1) :
    -8*(↑s:Int)-1-↑(12*(u/12):Nat)+↑r < -20*↑(u/12)+14 := by
  omega

theorem late (g : Beats T) (h : Launch x 0 L true) (n u : Nat) (d : u≤12*stepsTo T n+10) :
    frame x u (point T n-↑(T+u:Nat))=run clock (T+u) 0 := by
  rw [←anchor T n,moved,Int.add_zero]
  have e : frame background u (point T n-↑(T+u:Nat))=run background (T+u) (point T n) := by
    have a := congrFun (Ruler.add background T u) (point T n-↑(T+u:Nat))
    rw [steady g,frame,show point T n-↑(T+u:Nat)+↑(T+u:Nat)=point T n by omega] at a
    exact a.symm
  rw [←e]
  let s := u/12
  let r := u%12
  have a : u=12*s+r := by unfold s r;omega
  have v := untouched h s
  have eq : frame x (12*s+r) (point T n-↑(T+u:Nat)) =
      frame background (12*s+r) (point T n-↑(T+u:Nat)) := by
    rw [Ruler.add,Ruler.add background,Ruler.steady]
    apply light_cone
    intro j _ z
    apply v j
    rw [location g] at z
    have l := cover (r:=r) d (by unfold r;omega)
    change (-8:Int)*↑(stepsTo T n)-1-↑(12*s:Nat)+↑r < -20*↑s+14 at l
    omega
  rwa [←a] at eq

end Rule30.TrackSpool.Spindle.Axle.Station
