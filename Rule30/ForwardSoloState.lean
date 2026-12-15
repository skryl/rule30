import Rule30.ForwardSoloEmit

/-!
A real command is one pop followed by the complete appendant.
The internal reads of Emit never enter the reporting relation.
-/
namespace Rule30.ForwardSolo
open Rotor.Front.Pair.Compass
open Queue (phase production)
open Queue.Echo (Test verdict)
open Pulse (Word)
open CTS (Program Config next halted)
open ForwardSlice (Device device)
open ForwardTandem (Film item instruction)
open ForwardBounce (Desk Search Read Follows point)

structure State where
  lane : Lane
  slot : Nat

def Command (L : Film) (d : Nat) (H : Search) (table : Device) (x y : State) :=
  ∃ bit b, Pop H x.lane bit b ∧ Emit L d H (item table x.slot bit) b y.lane ∧
    y.slot=(x.slot+1)%table.size

def Seen (H : Search) (test : Test) (x : State) :=
  ∃ b a, Read H x.lane.head b a ∧ test x.slot b

def Active {p : Program} (O : Nat) (R : Desk → Prop) (x : State) (v : Config p) :=
  x.slot=v.phase.val ∧ Ready R x.lane ∧
    ∃ n, v.phase=phase p (3*n) ∧ O+x.lane.head.time=point x.lane.late n v.tape

variable {L : Film} {O d : Nat} {H : Search} {R : Desk → Prop} {p : Program}
  {x y z : State} {c : Config p} {table : Device} {test : Test}

theorem Command.unique (f : Follows O d H R)
    (h : Command L d H table x y) (g : Command L d H table x z) : y=z := by
  obtain ⟨_,_,m,i,q⟩ := h
  obtain ⟨_,_,m',i',q'⟩ := g
  obtain ⟨rfl,rfl⟩ := m.unique f m'
  cases y
  cases z
  exact (State.mk.injEq ..).mpr ⟨i.unique f i',q.trans q'.symm⟩

theorem Active.read (h : Active O R x c) (f : Follows O d H R) :
    ∃ a, Read H x.lane.head c.tape.head? a := by
  obtain ⟨_,g,n,_,e⟩ := h
  cases v : c.tape with
  | nil =>
    rw [v] at e
    obtain ⟨a,r,_⟩ := f.endmark g.1 e
    exact ⟨a,r⟩
  | cons b w =>
    rw [v] at e
    obtain ⟨a,r,_⟩ := f.pop g.1 e
    exact ⟨a,r⟩

theorem Active.seen (h : Active O R x c) (f : Follows O d H R) :
    Seen H test x ↔ verdict test c := by
  obtain ⟨a,v⟩ := h.read f
  constructor
  · rintro ⟨_,_,r,g⟩
    rwa [(r.unique f v).1,h.1] at g
  intro g
  exact ⟨_,a,v,h.1.symm ▸ g⟩

theorem System.step (s : System L O d H R) (h : Active O R x c) (g : ¬halted c) :
    ∃ y, Command L d H (device p) x y ∧ Active O R y (next c) := by
  obtain ⟨q,l,n,r,e⟩ := h
  cases c with
  | mk j t =>
    dsimp only at q r e
    subst j
    cases t with
    | nil => exact False.elim (g rfl)
    | cons bit t =>
      obtain ⟨b,m,u,j⟩ := s.pop l e
      let v := production p (3*n) bit
      obtain ⟨z,e',f,j'⟩ := s.emit u j v
      have turn : next (Config.mk (phase p (3*n)) (bit::t))=
          Config.mk (phase p (3*(n+1))) (t++v) := by
        unfold v
        rw [Nat.mul_succ]
        cases bit <;> simp [next,production] <;> exact Fin.ext (Queue.rotation ..)
      rw [turn]
      refine ⟨⟨z,(x.slot+1)%p.size⟩,⟨bit,b,m,?_,rfl⟩,?_,f,n+1,rfl,j'⟩
      · rw [q,instruction];exact e'
      rw [q,Nat.mul_succ]
      exact Queue.rotation p (3*n)

theorem System.advance (s : System L O d H R) (h : Active O R x c)
    (g : Command L d H (device p) x y) : Active O R y (next c) := by
  have e : ¬halted c := by
    intro u
    obtain ⟨_,r⟩ := h.read s.follows
    obtain ⟨_,_,z,_⟩ := g
    have v := (r.unique s.follows z.1).1
    rw [u] at v
    contradiction
  obtain ⟨_,u,k⟩ := s.step h e
  rw [g.unique s.follows u]
  exact k

end Rule30.ForwardSolo
