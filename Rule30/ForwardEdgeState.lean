import Rule30.ForwardEdgeEmit

/-!
The command has no rear survey input. It is driven by the front
pair, the current write marker and the walker. The logical command
index occurs only in the invariant.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data phase production panel)
open CTS (Program Config next halted)
open ForwardSlice (Device device)
open ForwardTandem (item instruction)
open ForwardBounce (Desk level date Read State Tracks)
open ForwardLocal (Fast probe)

structure Control where
  desk : State
  marker : Edge

def Command (d : Nat) (table : Device) (x y : Control) :=
  ∃ bit b, Read (probe d) x.desk.front (some bit) b ∧
    Emit d (item table x.desk.slot bit) b x.marker y.desk.front y.marker ∧
    y.desk.slot=(x.desk.slot+1)%table.size

def Active {p : Program} (O : Nat) (Ready : Desk → Prop) (n : Nat)
    (x : Control) (c : Config p) :=
  x.desk.slot=c.phase.val ∧ Ready x.desk.front ∧ c.phase=phase p (3*n) ∧
    O+x.desk.front.time=date n c.tape ∧ Track p O x.marker n c.tape

variable {p : Program} {d O n : Nat} {Ready : Desk → Prop} {x y z : Control}
  {c : Config p} {table : Device}

theorem Command.unique (f : Fast O d Ready)
    (h : Command d table x y) (g : Command d table x z) : y=z := by
  obtain ⟨_,_,m,i,q⟩ := h
  obtain ⟨_,_,m',i',q'⟩ := g
  obtain ⟨e,rfl⟩ := m.unique f.toFollows m'
  obtain rfl := Option.some.inj e
  obtain ⟨v,u⟩ := i.unique i'
  have l := q.trans q'.symm
  cases y with
  | mk a _ =>
    cases z with
    | mk b _ =>
      cases a
      cases b
      simp_all

theorem Active.tracks (h : Active O Ready n x c) : Tracks O 0 Ready x.desk c := by
  obtain ⟨q,l,r,e,_⟩ := h
  exact ⟨q,l,n,r,Nat.zero_le _,e⟩

theorem Active.marker (h : Active O Ready n x c) :
    ray x.marker.port=(panel p).tap (3*(n+c.tape.length)+1) ∧
      ForwardLocal.now (data p).length x.marker.port.pose<
        ForwardLocal.now (data p).length x.desk.front := by
  obtain ⟨_,_,_,e,s⟩ := h
  refine ⟨?_,(s.before e).2⟩
  rw [s.position,level,Queue.limit,Nat.mul_add]

theorem Active.step (h : Active O Ready n x c) (f : Fast O (data p).length Ready)
    (g : ¬halted c) :
    ∃ y, Command (data p).length (device p) x y ∧ Active O Ready (n+1) y (next c) := by
  obtain ⟨q,l,r,e,s⟩ := h
  cases c with
  | mk j t =>
    dsimp only at q r e s
    subst j
    cases t with
    | nil => exact False.elim (g rfl)
    | cons bit t =>
      obtain ⟨b,m,u,j⟩ :=
        f.toFollows.pop (late:=true) (n:=n) (bit:=bit) (w:=t) l e
      let v := production p (3*n) bit
      obtain ⟨a,z,o,i,k,w⟩ := s.pop.emit f u j v
      have turn : next (Config.mk (phase p (3*n)) (bit::t))=
          Config.mk (phase p (3*(n+1))) (t++v) := by
        unfold v
        rw [Nat.mul_succ]
        cases bit <;> simp [next,production] <;> exact Fin.ext (Queue.rotation ..)
      rw [turn]
      refine ⟨⟨⟨a,(x.desk.slot+1)%p.size⟩,z⟩,⟨bit,b,m,?_,rfl⟩,?_,k,rfl,w,i⟩
      · rw [q,instruction];exact o
      rw [q,Nat.mul_succ]
      exact Queue.rotation p (3*n)

theorem Active.advance (h : Active O Ready n x c) (f : Fast O (data p).length Ready)
    (g : Command (data p).length (device p) x y) : Active O Ready (n+1) y (next c) := by
  have e : ¬halted c := by
    intro u
    obtain ⟨_,r⟩ := h.tracks.read f.toFollows
    obtain ⟨_,_,z,_⟩ := g
    have v := (r.unique f.toFollows z).1
    rw [u] at v
    contradiction
  obtain ⟨_,u,k⟩ := h.step f e
  rw [g.unique f u]
  exact k

end Rule30.ForwardEdge
