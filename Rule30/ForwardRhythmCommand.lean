import Rule30.ForwardRhythmState

/-!
The command clock and marker are valid at every genuine Queue
opening. Before the end contact the selected front ray lies
strictly above the marker in the moving frame.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (data panel production phase)
open Pulse (Word)
open CTS (Program Config next halted)
open ForwardSlice (device)
open ForwardTandem (instruction)
open ForwardBounce (level depth)
open ForwardEdge (ray)

variable {p : Program} {O n : Nat} {c : Config p} {s t : State}

theorem Live.step (h : Live O n s c) (g : ¬halted c) :
    ∃ t, Command (data p).length (device p) s t ∧ Live O (n+1) t (next c) := by
  obtain ⟨a,e,q,l⟩ := h
  cases c with
  | mk j t =>
    dsimp only at a e q l
    subst j
    cases t with
    | nil => exact False.elim (g rfl)
    | cons bit t =>
      obtain ⟨m,r,u,_,_,f⟩ := a.pop
      let v := production p (3*n) bit
      obtain ⟨b,y,i,k,o⟩ := e.pop.emit f v
      have turn : next (Config.mk (phase p (3*n)) (bit::t))=
          Config.mk (phase p (3*(n+1))) (t++v) := by
        unfold v
        rw [Nat.mul_succ]
        cases bit <;> simp [next,production] <;> exact Fin.ext (Queue.rotation ..)
      rw [turn]
      refine ⟨⟨b,m.clock,y,(s.slot+1)%p.size⟩,
        ⟨m,bit,r,u,?_,rfl,rfl⟩,o,k,?_,rfl⟩
      · rw [q,instruction];exact i
      rw [q,Nat.mul_succ]
      exact Queue.rotation p (3*n)

theorem Live.advance (h : Live O n s c) (g : ¬halted c)
    (u : Command (data p).length (device p) s t) : Live O (n+1) t (next c) := by
  obtain ⟨_,m,k⟩ := h.step g
  rw [u.unique m]
  exact k

theorem Live.sense (h : Live O n s c) :
    ∃ e, Read (data p).length s.front s.carry e ∧
      e.bit=some (c.tape.head?.getD false) ∧ ray s.marker.port<ray e.port := by
  have a := h.front
  have m := h.edge.position
  cases g : c.tape with
  | nil =>
    rw [g] at a m
    obtain ⟨e,r,u,_,k,_⟩ := a.drain
    refine ⟨e,r,u,?_⟩
    rw [m,k.position]
    exact (panel p).decreasing (by simp [level,Queue.limit])
  | cons b w =>
    rw [g] at a m
    obtain ⟨e,r,u,_,k,_⟩ := a.pop
    refine ⟨e,r,u,?_⟩
    rw [m,k.position]
    apply (panel p).decreasing
    unfold depth level Queue.limit
    rw [List.length_cons]
    split <;> omega

theorem Live.marker (h : Live O n s c) :
    ray s.marker.port=(panel p).tap (3*(n+c.tape.length)+2) ∧
      ForwardLocal.now (data p).length s.marker.port.pose<
        ForwardLocal.now (data p).length s.front := by
  refine ⟨?_,(h.edge.before h.front).2⟩
  rw [h.edge.position,level,Queue.limit,Nat.mul_add]

end Rule30.ForwardRhythm
