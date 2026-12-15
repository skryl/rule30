import Rule30.QueueVetoRead

/-! Recover the address and elapsed age of any genuine chain of
physical Queue commands. Each step uses its unique actual return. -/
namespace Rule30.QueueVeto
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next Config)
open Siren (after)
open Plan (Target)


open Ruler (frame)

theorem located {a : CTS.Program} (c : Config a) (j n t : Nat)
    (g : c.phase=Queue.phase a j)
    (h : Siren.Visit a (Queue.install a j c.tape) n t) :
    frame (Queue.install a j c.tape) t = Queue.install a (j+3*n) (after c n).tape ∧
    (Queue.panel a).P*Queue.launch j c.tape + t =
      (Queue.panel a).P*Queue.launch (j+3*n) (after c n).tape := by
  induction n generalizing j t c with
  | zero =>
    rw [Siren.Visit] at h
    rw [h,Ruler.origin]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨i,w⟩ := c
    dsimp only at g
    subst i
    rw [Siren.Visit] at h
    obtain ⟨k,u,e,f,rfl⟩ := h
    cases w with
    | nil =>
      have := ((Queue.last ..).mp e).1
      contradiction
    | cons b w =>
      obtain ⟨_,rfl⟩ := (Queue.step ..).mp e
      rw [Queue.ticks,(Queue.hardware ..).1] at f ⊢
      let z : Config a := next ⟨Queue.phase a j,b::w⟩
      have wrote : w++Queue.production a j b=z.tape := by
        cases b <;> simp [z,next,Queue.production]
      have row : frame (Queue.install a j (b::w)) ((Queue.panel a).P*Queue.cost a j b w)=
          Queue.install a (j+3) z.tape := by
        change (Queue.panel a).after _ _=_
        rw [Queue.result,wrote]
      rw [row] at f
      have nxt : z.phase=Queue.phase a (j+3) := Fin.ext (Queue.rotation a j)
      obtain ⟨l,r⟩ := ih z _ _ nxt f
      rw [Ruler.add,row,show j+3*(n+1)=j+3+3*n by omega]
      refine ⟨l,?_⟩
      rw [←Nat.add_assoc,←Nat.mul_add,(Queue.crossed ..).2,wrote]
      exact r

end Rule30.QueueVeto
