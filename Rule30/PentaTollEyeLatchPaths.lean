import Rule30.PentaTollEyeLatchRecord

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

variable {w : Record} {x : Row}

/-- Simultaneous readings on the actual orbit and a separate version
with one intervention at the first pickup. -/
structure Path (x : Row) (w : Record) : Prop where
  launch : Slice x 10205 w.launch
  panel : Slice x 69106 w.panel
  pick : Slice x 69193 w.pick
  half : Slice x 69537 w.half
  leave : Slice x 79742 w.leave
  edge : Slice x 138643 w.edge
  gate : Slice x 138730 w.gate
  finish : Slice x 139074 w.finish
  changed : Packet.Has (run (flip (run x 69193) 220) 344) (-69537) 139082 w.changed
  other : Packet.Has (run (flip (run x 69193) 220) 69881) 0 8 w.other

theorem paths (p : Region x w.start) (r : Runs w) : Path x w := by
  have a : Slice x 10205 w.launch := advance (t:=0) (u:=10205) (n:=257746) (seed p) r.launch rfl rfl
  have b : Slice x 69106 w.panel := advance (t:=10205) (u:=58901) (n:=139944) a r.panel rfl rfl
  have c : Slice x 69193 w.pick := advance (t:=69106) (u:=87) (n:=139770) b r.pick rfl rfl
  have d : Slice x 69537 w.half := advance (t:=69193) (u:=344) (n:=139082) c r.half rfl rfl
  have e : Slice x 79742 w.leave := advance (t:=69537) (u:=10205) (n:=118672) d r.leave rfl rfl
  have f : Slice x 138643 w.edge := advance (t:=79742) (u:=58901) (n:=870) e r.edge rfl rfl
  have g : Slice x 138730 w.gate := advance (t:=138643) (u:=87) (n:=696) f r.gate rfl rfl
  have h : Slice x 139074 w.finish := advance (t:=138730) (u:=344) (n:=8) g r.finish rfl rfl

  have i := altered c
  rw [←r.edit] at i
  have j := r.changed i
  refine ⟨a,b,c,d,e,f,g,h,j,?_⟩
  have v : Across w.edit 69881 8 w.other := Across.join (u:=344) (v:=69537) r.changed r.other
  have ans := v i
  rw [show (-69881:Int)+↑(69881:Nat)=0 by decide] at ans
  exact ans

def crop (u k n : Nat) := (u >>> k)%2^n

theorem take {a j : Int} {u v k n m : Nat} (h : Packet.Has x a n u)
    (s : a+↑k=j) (l : k+m≤n) (v0 : crop u k m=v) :
    Packet.Has x j m v := by
  intro i e
  rw [←v0,crop,Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and,
    Nat.testBit_shiftRight,h _ (by omega)]
  congr 1;omega

theorem single {a j : Int} {u k n : Nat} {b : Bool} (h : Packet.Has x a n u)
    (s : a+↑k=j) (l : k<n) (v0 : u.testBit k=b) :
    x j=b := by rw [←s,←h k l,v0]

end Rule30.Penta.Toll.EyeLatch
