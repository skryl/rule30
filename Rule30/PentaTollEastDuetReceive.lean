import Rule30.PentaTollEastDuetPin
import Rule30.PentaTollEastDuetChart

namespace Rule30.Penta.Toll.East.Duet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! The lower pair at every tick is independent of the symbol,
so the same fixed western tape supplies all four outcomes. -/

def bottom (y : Row) := Restart.under clock 314 314 (Fir.view y (-314))

theorem boundary (i : Digit) (t p : Nat) (l : t<304) (u : p<2) :
    (evolve (jam i) t).testBit p=(clock (10+t)).testBit p := by
  rw [East.train (history i) t p l u,clock,clock,←Nat.shiftRight_add,Nat.mul_add]

variable {x y : Row}

theorem Set.pairs (h : Set x) {t : Nat} (a : t<314) :
    Strip (Ruler.frame x t) 0 2 (clock t) := by
  intro r l
  rw [Int.zero_add]
  by_cases b : t<10
  · have u := h.initial.after (m:=2) t (by omega) r l
    rw [show (0:Int)+↑t+↑r=↑r+↑t by omega] at u
    rw [Ruler.frame,←u]
    exact before ⟨t,b⟩ ⟨r,l⟩
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
  rw [e,Ruler.add,((Holly.Home.Nine.Edge.begin h.started).advance
    (verified _)).2 u (by omega) r l,boundary _ _ _ (by omega) l]

theorem Set.exposed (h : Set x) : Has (Ruler.frame x 314) 0 24 (message (input x)) := by
  rw [show 314=10+304 by rfl,Ruler.add]
  exact ((Holly.Home.Nine.Edge.begin h.started).advance (verified _)).1

theorem Set.lower (h : Set x) (a : LeftEq x (bottom y)) : LeftEq (Ruler.frame x 314) y := by
  have v := Restart.realized (x:=x) (t:=0) (d:=314) (j:=314) (c:=clock) (y:=Fir.view y (-314))
    (by intro r l;rw [run];exact a _ (by omega)) (by
      intro r l
      rw [Nat.zero_add,show (314:Int)-↑(314:Nat)-↑(0:Nat)=0 by decide]
      exact h.pairs l)
  intro j l
  rw [Ruler.frame,←Nat.zero_add 314,v _ (by omega),Fir.view]
  congr 1;omega



end Rule30.Penta.Toll.East.Duet
