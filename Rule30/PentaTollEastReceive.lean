import Rule30.PentaTollEastPin

namespace Rule30.Penta.Toll.East
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! The unrestricted bit is consumed by the same physical
receiver as the ordinary arrivals. All western cells are common. -/

def bottom (y : Row) := Restart.under clock 314 314 (Fir.view y (-314))

variable {x y : Row} {i : Branch}

theorem Set.prior (h : Set x i) {t : Nat} (a : t<delay i) (r : Nat) (l : r<2) :
    Ruler.frame x t r=(clock t).testBit r := by
  have q := timing i
  by_cases b : t<wait (label i)
  · rw [h.pre (by omega) _ (by omega) (by omega),Ivy.ideal]
    exact before ⟨t,by omega⟩ ⟨r,l⟩
  have z : t<2 := by unfold delay at a;split at a <;> omega
  have v : Has x 0 426 calm := by
    intro k y
    rw [←show face.testBit k=calm.testBit k from faceCalm ⟨k,y⟩,h.2.1 k y]
  have u := v.after (m:=2) t (by omega) r l
  rw [show (0:Int)+↑t+↑r=↑r+↑t by omega] at u
  rw [Ruler.frame,←u]
  exact before ⟨t,by omega⟩ ⟨r,l⟩

theorem Set.pairs (h : Set x i) {t : Nat} (a : t<314) :
    Strip (Ruler.frame x t) 0 2 (clock t) := by
  intro r l
  rw [Int.zero_add]
  have q := timing i
  by_cases b : t<delay i
  · exact h.prior b _ l
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
  rw [e,Ruler.add,((Holly.Home.Nine.Edge.begin h.started).advance
    (verified i)).2 u (by omega) r l,boundary _ _ _ (by omega) l]

theorem Set.exposed (h : Set x i) : Has (Ruler.frame x 314) 0 24 (message i) := by
  rw [←(timing i).1,Ruler.add]
  exact ((Holly.Home.Nine.Edge.begin h.started).advance (verified i)).1

theorem Set.lower (h : Set x i) (a : LeftEq x (bottom y)) : LeftEq (Ruler.frame x 314) y := by
  have v := Restart.realized (x:=x) (t:=0) (d:=314) (j:=314) (c:=clock) (y:=Fir.view y (-314))
    (by intro r l;rw [run];exact a _ (by omega)) (by
      intro r l
      rw [Nat.zero_add,show (314:Int)-↑(314:Nat)-↑(0:Nat)=0 by decide]
      exact h.pairs l)
  intro j l
  rw [Ruler.frame,←Nat.zero_add 314,v _ (by omega),Fir.view]
  congr 1;omega

end Rule30.Penta.Toll.East
