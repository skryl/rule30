import Rule30.TrackSpoolSpindlePortalShadeLatchRotorDecision
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorStock

/-!
The bit selected by a predicate of the eight states becomes the
marker for another arithmetic operation. A single charge converts
the marker into an ordinary count, then a clearing operation keeps
the count and restores the original low-marker entry. These are
forward steps on the same row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade.Latch.Rotor.Decision
open Grid.Revisit.ClockRail.Machine
variable {x s : Tape} {n i : Nat} {q : Index} {a b : Bool}
abbrev Query := Index → Bool
variable {f : Query}

def outlet (f : Query) (s : Tape) := test f (Renew.adapter .keep s)

theorem mark (l : 2≤n) (d : drop x n=join q (outlet f s)) :
    Restart.At (steps x 116) (n+187) (0,f q) s := by
  obtain ⟨p,v⟩ := readout f l d
  have t : drop (steps x 112) (n+167+1)=Renew.adapter .keep s := v
  obtain ⟨h,e⟩ := Renew.release (by omega) t
  rw [p] at h
  rw [show 116=112+4 by decide,steps_add]
  exact ⟨by omega,h,e⟩

theorem executeNext {v : List Restart.Op} (l : 2≤n)
    (d : drop x n=join q (outlet f (Restart.load v s)))
    (ok : Restart.Valid v (0,f q)) :
    Restart.At (steps x (116+Restart.age v)) (n+187+Restart.span v)
      (Restart.finish v (0,f q)) s := by
  rw [steps_add]
  exact Restart.execute (mark l d) ok

def reset (f : Query) (s : Tape) :=
  outlet f (Restart.room false (Race.Guard.load false s))

theorem resetAt (l : 2≤n) (d : drop x n=join q (reset f s)) :
    Restart.At (steps x 746) (n+1095) ((f q).toNat,false) s := by
  obtain ⟨u,h,v⟩ := mark l d
  obtain ⟨h,v⟩ := Restart.charge (i:=0) u h v
  rw [Nat.zero_add,show (false != f q)=f q by cases f q <;> rfl] at h
  have r := Race.Guard.execute (by omega) h v
  rw [show 746=116+495+135 by decide,steps_add,steps_add _ _ 495]
  exact ⟨by omega,r⟩

def stage (b : Bool) (f : Query) (s : Tape) := install b (reset f s)
def result (i : Nat) (b : Bool) (f : Query) := f (encode (classify i) b)

theorem cycle (h : Restart.At x n (i,a) (stage b f s)) :
    Restart.At (steps x 945) (n+1354) ((result i b f).toNat,false) s := by
  have v := launch h.1 h.2.1 h.2.2
  rw [show 945=199+746 by decide,steps_add]
  exact resetAt (by omega) v

theorem signal (h : Restart.At x n (i,a) (stage b f s)) :
    steps x 311 (n+426)=result i b f := by
  have v := launch h.1 h.2.1 h.2.2
  rw [show 311=199+112 by decide,steps_add]
  exact (readout f (by omega) v).1

def machine (z : List Bool) (b : Bool) (g : List Op) (f : Query) (s : Tape) :=
  seed z b (program g (outlet f s))

theorem control (z : List Bool) (b : Bool) (g : List Op) (f : Query) (s : Tape) :
    let x := machine z b g f s
    let t := date z.length g
    let n := site z.length g
    let u := f (reached z b g)
    steps x (t+112) (n+167)=u ∧
    Restart.At (steps x (t+116)) (n+187) (0,u) s := by
  have d := reach z b g (outlet f s)
  have l : 2≤site z.length g := by unfold site;omega
  dsimp only
  rw [steps_add,steps_add _ _ 116]
  exact ⟨(readout f l d).1,mark l d⟩

end Shade.Latch.Rotor.Decision
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
