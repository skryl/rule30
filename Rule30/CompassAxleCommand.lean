import Rule30.CompassAxleWrite

/-!
The program slot advances once per command independently of
the number of shifts made during a write. An empty tape consumes
a tentative zero with no output before the distinct stop contact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Axle

open Queue (data code launch production)
open Pulse (Word)
open CTS (Program Config halted next initial)
open ForwardSlice (Device device)
open ForwardTandem (item instruction)
open ForwardBounce (Desk)
open ForwardRhythm (Hit Read Active width)

structure State where
  pair : Desk
  clock : Int
  slot : Nat

def first (d : Nat) (x : Row) : State := ⟨ForwardBounce.start d x,width d 0,0⟩

def Command (d : Nat) (D : Device) (s t : State) :=
  ∃ e b, Read d s.pair s.clock e ∧ e.bit=some b ∧
    Write d (item D s.slot b) (e.out d) e.clock t.pair t.clock ∧
    t.slot=(s.slot+1)%D.size

def Tracks {p : Program} (O : Nat) (s : State) (c : Config p) :=
  s.slot=c.phase.val ∧ ∃ k n, c.phase=Queue.phase p (3*k) ∧ k≤n ∧
    Active p O false n c.tape s.pair s.clock

variable {p : Program} {w : Word} {O d : Nat} {D : Device} {s t v : State}
  {c : Config p}

theorem Command.unique (f : Command d D s t) (g : Command d D s v) : t=v := by
  obtain ⟨_,_,h,i,j,k⟩ := f
  obtain ⟨_,_,h',i',j',k'⟩ := g
  obtain rfl := h.unique h'
  obtain rfl := Option.some.inj (i.symm.trans i')
  obtain ⟨a,b⟩ := j.unique j'
  cases t
  cases v
  exact (State.mk.injEq ..).mpr ⟨a,b,k.trans k'.symm⟩

theorem tracks (p : Program) (w : Word) :
    Tracks (launch 0 w) (first (data p).length ((code p).row w)) (initial p w) := by
  refine ⟨rfl,0,0,Fin.ext (by simp [initial,Queue.phase]),Nat.le_refl _,
    ForwardRhythm.initial p w,?_,rfl⟩
  simp [first,ForwardBounce.start,initial,ForwardRhythm.point,ForwardRhythm.base,ForwardBounce.stage_first]

theorem Tracks.read (a : Tracks O s c) :
    ∃ e, Read (data p).length s.pair s.clock e ∧
      e.bit=some (c.tape.head?.getD false) := by
  obtain ⟨_,_,_,_,_,g⟩ := a
  cases h : c.tape with
  | nil =>
    rw [h] at g
    obtain ⟨e,r,u,_⟩ := g.drain
    exact ⟨_,r,u⟩
  | cons b w =>
    rw [h] at g
    obtain ⟨e,r,u,_⟩ := g.pop
    exact ⟨_,r,u⟩

theorem Tracks.step (a : Tracks O s c) (f : ¬halted c) :
    ∃ t, Command (data p).length (device p) s t ∧ Tracks O t (next c) := by
  obtain ⟨q,k,n,j,l,h⟩ := a
  cases c with
  | mk i r =>
    dsimp only at q j h
    subst i
    cases r with
    | nil => exact False.elim (f rfl)
    | cons b r =>
      obtain ⟨e,g,u,_,_,m⟩ := h.pop
      let v := production p (3*k) b
      obtain ⟨z,y,i,w',g',o⟩ := write m v (by omega)
      have turn : next (Config.mk (Queue.phase p (3*k)) (b::r))=
          Config.mk (Queue.phase p (3*(k+1))) (r++v) := by
        unfold v
        rw [Nat.mul_succ]
        cases b <;> simp [next,production] <;> exact Fin.ext (Queue.rotation ..)
      rw [turn]
      refine ⟨⟨z,y,(s.slot+1)%p.size⟩,⟨e,b,g,u,?_,rfl⟩,?_,k+1,i,rfl,by omega,g'⟩
      · rw [q,instruction]
        exact w'
      rw [q,Nat.mul_succ]
      exact Queue.rotation p (3*k)

theorem Tracks.advance (a : Tracks O s c) (f : ¬halted c)
    (g : Command (data p).length (device p) s t) : Tracks O t (next c) := by
  obtain ⟨_,h,k⟩ := a.step f
  rw [g.unique h]
  exact k

theorem Tracks.empty (a : Tracks O s c) (f : halted c) :
    ∃ t e, Command (data p).length (device p) s t ∧
      Read (data p).length t.pair t.clock e ∧ e.bit=none := by
  obtain ⟨q,k,_,j,_,m⟩ := a
  rw [f] at m
  obtain ⟨e,r,u,_,_,h⟩ := m.drain
  obtain ⟨z,i,l,_⟩ := h.stop
  refine ⟨⟨e.out (data p).length,e.clock,(s.slot+1)%p.size⟩,z,
    ⟨e,false,r,u,?_,rfl⟩,i,l⟩
  rw [q,j,instruction]
  exact .idle

end Rule30.Rotor.Front.Pair.Compass.Axle
