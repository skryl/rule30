import Rule30.TrackSpoolSpindlePortalContactLineAlarm
import Rule30.GridRevisitPhaseForkWakeSubtractHoldWest

/-!
The line initializer has fixed periodic exteriors. Only literal
sites in the variable word and the one selector depend on the input.
Periodicity is proved by reversing one tick at a time from release.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact.Line
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold (Periodic backward)

def tail (x : Row) : Tape := fun j=>x (-1-↑j)

private theorem earlier (x : Row) :
    tail x=Delay.undo (x 0,x 1) (tail (Ruler.frame x 1)) := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [tail]
    match i with
    | 0 =>
      rw [Delay.undo,tail,HeadPilot.tick,Ruler.origin,localRule]
      change x (-1)=(x (-1) ^^ (x 0 || x 1) ^^ (x 0 || x 1))
      simp
    | 1 =>
      rw [Delay.undo,←ih 0 (by decide),tail,tail,HeadPilot.tick,Ruler.origin,localRule]
      change x (-2)=(x (-2) ^^ (x (-1) || x 0) ^^ (x (-1) || x 0))
      simp
    | i+2 =>
      rw [Delay.undo,←ih (i+1) (by omega),←ih i (by omega),tail,tail,tail,HeadPilot.tick,Ruler.origin,
        localRule,show (-1:Int)-↑(i+2:Nat)+1= -1-↑(i+1:Nat) by omega,
        show (-1:Int)-↑(i+2:Nat)+2= -1-↑i by omega]
      simp

theorem retreat (x : Row) (t : Nat) (p : Periodic (tail (Ruler.frame x t))) :
    Periodic (tail x) := by
  induction t with
  | zero => rwa [Ruler.origin] at p
  | succ t ih =>
    rw [Ruler.add] at p
    obtain ⟨a,r,g,h⟩ := p
    apply ih
    rw [earlier]
    obtain ⟨b,q,l,_,e⟩ := backward h g (Ruler.frame x t 0,Ruler.frame x t 1)
    exact ⟨b,q,l,e⟩

theorem periodic : Periodic (tail (raw first false)) := by
  apply retreat _ begin
  refine ⟨2,1,by decide,?_⟩
  intro j l
  have q := (supplies ((start 0).valid false)).2 (-1-↑(j+1:Nat))
  exact (q _ (by omega) (by omega)).trans
    (by
      change seed (-1-↑(j+1:Nat))=initial first false (-1-↑j)
      rw [q (-1-↑j) (by omega) (by omega),seed,seed,if_neg (by omega),if_neg (by omega),
        decide_eq_false (by omega),decide_eq_false (by omega)])

theorem extension (a : Bool) (w : Tape) (j : Nat) (h : ∀d,j≤d → w d=false)
    (z : Int) (l : z≤slot (padding+j)) : host a w z=raw first false z := by
  rw [number] at l
  have p := east first
  rw [host,board,common first a false _ (by omega),flag,padded,if_neg (by omega),
    h _ (by omega),Bool.and_false,Bool.xor_false]

theorem fixed :
    ∃q p : Nat,0<p ∧ ∀(a : Bool) (w : Tape) (n : Nat),
    (∀d,n≤d → w d=false) → ∀j,q+2*n≤j →
    host a w (-1-↑(j+p:Nat))=host a w (-1-↑j) := by
  obtain ⟨u,p,l,r⟩ := periodic
  refine ⟨u+4+2*padding,p,l,?_⟩
  intro a w n h j m
  rw [extension a w n h _ (by rw [number];omega),
    extension a w n h _ (by rw [number];omega)]
  exact r j (by omega)

end Contact.Line

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
