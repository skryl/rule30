import Rule30.TrackSpoolSpindlePortalShadeIssue

/-!
Advance the cut one actual site west, preserving time. A temporal
trit and the live bit on the cut determine the trit seen one site
farther west. The bit can be retained and used in a later step.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
variable {x : Tape} {n : Nat} {u v : Trace} {p : Carry} {b : Bool}

def next (u : Trace) (b : Bool) := fillTrace u.reverse (fun _=>b) 0
def issueBit : Trace → Bool → Trace
  | [],_ => []
  | q::u,b => Growth.triple q.bit b :: issueBit u (b ^^ q.opened)

theorem rawStep (h : Future x n (p::u)) :
    state (push x) (n+1)=Growth.triple p.bit (x n) ∧ push x n=(x n ^^ p.opened) := by
  have t := (future_cons.mp h).1
  have a : (state (push x) (n+1)).bit=x n := congrFun (RingScan.recover x) _
  have z := open_next (push x) n
  rw [t,RingScan.recover] at z
  have f := Repeat.before x n 1
  change drop (push x) n=fill (state (push x) n) (drop x n) at f
  have g : ∀q : Carry,∀a b : Bool,q.bit=b → q.opened=(b || a) → q=Growth.triple a b := by intro q;cases q <;> decide
  refine ⟨g _ _ _ a z,?_⟩
  rw [t] at f
  exact congrFun f 0

theorem pushOne (h : Future x n u) : Future x (n+1) (issueBit u (x n)) := by
  induction u generalizing x with
  | nil => rfl
  | cons p u ih =>
    rw [issueBit,future_cons,←(rawStep h).2]
    exact ⟨(rawStep h).1,ih (future_cons.mp h).2⟩

theorem bit (h : Future x n u) : steps x u.length n=next u (x n) := by
  have p := Repeat.before x n u.length
  rw [show trace _ _ _=u.reverse from h] at p
  exact (congrFun p 0).trans (fillLocalMany (x:=drop x n) (y:=fun _=>x n)
    (n:=1) (fun i l=>by rw [show i=0 by omega];rfl) _ 0 (by omega))

theorem nextCons (p : Carry) (u : Trace) (b : Bool) :
    next (p::u) b=next u (b ^^ p.opened) := by
  rw [next,next,List.reverse_cons,fill_append]
  apply fillLocalMany (n:=1) _ _ _ (by decide)
  intro i l
  rw [show i=0 by omega];rfl

theorem part (u v : Trace) (b : Bool) :
    issueBit (u++v) b=issueBit u b++issueBit v (next u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons p u ih => rw [List.cons_append,issueBit,issueBit,ih,nextCons,List.cons_append]

end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
