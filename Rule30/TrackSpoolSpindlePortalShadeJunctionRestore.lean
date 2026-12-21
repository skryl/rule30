import Rule30.TrackSpoolSpindlePortalShadeJunctionSelect
import Rule30.GridRevisitClockRailCounterRestartScript

/-!
Return a generated answer to the original P15 port. The count is
reset to zero. Its three-way test has been evaluated physically,
and the resulting marker is ready to control the next charge. Any
legal continuation may be installed before the two programs run.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Junction
variable {x s : Tape} {n i j k : Nat} {a b c : Bool}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {f : Query} {v : List Op}

def outlet (f : Query) (s : Tape) := Renew.adapter (mode f) s
def install (f : Query) (s : Tape) := load false (probe (choose f) (outlet f s))

theorem returning (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=install f s) :
    state (push (steps x 97)) (n+128)=three i ∧
    steps x 103 (n+136)=bit (choose f) (three i) ∧
    drop (steps x 103) (n+137)=outlet f s := by
  obtain ⟨w,_⟩ := Stage.unpack d
  have q := (split (issue l w h)).2
  have r := (forward l h d).2
  have p := exposed (by omega) q r
  have g := present (by omega) q r
  rw [show 97=60+37 by decide,show 103=60+43 by decide,steps_add,steps_add]
  exact ⟨p,g⟩

theorem restore (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=install f s) :
    Restart.At (steps x 107) (n+156) (0,f (three i)) s := by
  obtain ⟨_,q,e⟩ := returning l h d
  have t : drop (steps x 103) (n+136+1)=Renew.adapter (mode f) s := e
  obtain ⟨u,b⟩ := Renew.release (by omega) t
  rw [q,table] at u
  rw [show 107=103+4 by decide,steps_add]
  exact ⟨by omega,u,b⟩

theorem next (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=install f (Restart.load v s))
    (p : Restart.Valid v (0,f (three i))) :
    Restart.At (steps x (107+Restart.age v)) (n+156+Restart.span v)
      (Restart.finish v (0,f (three i))) s := by
  rw [steps_add]
  exact Restart.execute (restore l h d) p

theorem count (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=install f (Restart.room b s)) :
    Restart.At (steps x 602) (n+869) ((b != f (three i)).toNat,f (three i)) s := by
  obtain ⟨l,t,e⟩ := restore l h d
  have g := Restart.charge (i:=0) l t e
  rw [Nat.zero_add] at g
  rw [show 602=107+495 by decide,steps_add]
  exact ⟨by omega,g⟩

end Junction
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
