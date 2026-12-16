import Rule30.MovingReelMarchTripleLine

/-!
Read a three-site vector every 26 ticks. Both the nonlinear
recurrence and its two-step return are equations on the sites
themselves. Each step retains all three bits.
-/
namespace Rule30.MovingReel.March.Triple
open Cache (keep)
open Echo (Has route)

def sample (z : Row) (i : Nat) := triple (station z (5+i))

theorem sites (z : Row) (i : Nat) :
    sample z i=(run z (140+26*i) (-42-13*(i:Int)),
      run z (140+26*i) (-24-13*(i:Int)),run z (140+26*i) (-23-13*(i:Int))) := by
  rw [sample,triple,station,ForwardLoom.Braid.view_run,ForwardLoom.Braid.view,
    ForwardLoom.Braid.view,ForwardLoom.Braid.view,←run_add,
    show 26*(5+i)+10=140+26*i by omega,
    show position (5+i)+23= -42-13*(i:Int) by unfold position;omega,
    show position (5+i)+41= -24-13*(i:Int) by unfold position;omega,
    show position (5+i)+42= -23-13*(i:Int) by unfold position;omega]

variable (a b c : Bool) (i : Nat)

theorem live : ∃u v, Drive.West (station (start a b c) (5+i)) loop ∧
    Has (station (start a b c) (5+i)) (record u b v) := by
  induction i with
  | zero => exact ⟨a,c,running a b c 0⟩
  | succ i ih =>
    obtain ⟨u,v,w,h⟩ := ih
    have e : Echo.West (station (start a b c) (5+i)) (route [keep] (Drive.field loop)) := by
      rw [←show Drive.field loop=route [keep] (Drive.field loop) from fixed 1]
      exact w
    have f := pass u b v e h
    rw [Echo.compose] at f
    exact ⟨!u,v ^^ b,f⟩

theorem feedback : sample (start a b c) (i+1)=action (sample (start a b c) i) := by
  obtain ⟨u,v,w,h⟩ := live a b c i
  have e : Echo.West (station (start a b c) (5+i)) (route [keep] (Drive.field loop)) := by
    rw [←show Drive.field loop=route [keep] (Drive.field loop) from fixed 1]
    exact w
  have f := (pass u b v e h).2
  rw [Echo.compose] at f
  rw [sample,sample,observe h,nextSignal]
  exact observe f

theorem repeated : sample (start a b c) (i+2)=sample (start a b c) i := by
  rw [feedback,feedback,twice]

theorem reads : sample (start a b c) (2*i)=(a,a ^^ b ^^ c,if a then b else c) :=
  observe (running a b c i).2

theorem recover : separate (sample (start a b c) (2*i))=(a,b,c) := by
  rw [reads]
  exact decoded a b c

end Rule30.MovingReel.March.Triple
