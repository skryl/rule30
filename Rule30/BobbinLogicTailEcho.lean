import Rule30.BobbinLogicTailBounds

/-! Any terminal that returns itself on both data arms must be live.
The arbitrary-history bound therefore applies to the relaxed direct
echo as well as to the original literal controller. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock
open Ages (units unitWord digit)
open Drift (Sends)
open Action (below rep)
set_option Elab.async false

variable {m t s x h : Tape} {b : Bool}

theorem returning (u : Sends (3::s) (units (digit b)) x [])
    (d : Sends x (units 5) x unitWord) (a : Action.act m x=h)
    (p : Sends h [2] h (rep [2] 5)) (z : Ages.Fold.SendsTo h t (s++[3]) t) :
    Key b m t := by
  refine ⟨s,x,h,u,d,a,p,z.1,?_⟩
  intro e
  have j := z.2.flip
  rw [e] at j
  exact Pulse.Lock.needLast u d p z.1 j

theorem echo {c v : Program} (k : Ages.Fold.Echoes c v) : 4≤Energy.mass c.last := by
  apply minimum (m:=c.middle)
  intro b
  obtain ⟨a,t⟩ := k (some b)
  have p : Sends (Direct.passive (some b) 0 1) [2] (Direct.passive (some b) 0 1)
      (rep [2] 5) := Direct.push (some b) 0 1 1
  cases b
  · exact returning (s:=(Ages.A false).tail) (Ages.head false) (Ages.bulk false) a.1 p t
  · exact returning (s:=(Ages.A true).tail) (Ages.head true) (Ages.bulk true) a.1 p t

theorem literal {c v : Program} (k : Direct.Echoes c v) : 4≤Energy.mass c.last :=
  echo (v:=v) (Ages.Fold.ofExact k)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock
