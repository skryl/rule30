import Rule30.ForwardTandemPrime

/-!
A command consults the loaded slot only after the front reads a
symbol. The phase is bounded by the table size. Neither time
cursor goes back and neither anchor ever moves up.
-/
namespace Rule30.ForwardTandem
open Rotor.Front.Pair.Compass
open Queue (phase production)
open Queue.Echo (Test verdict)
open Pulse (Word)
open CTS (Program Config next halted)
open ForwardSlice (Device device)

structure Rig where
  main : Cursor
  rear : Cursor
  slot : Nat

def Command (L : Film) (d : Device) (x y : Rig) :=
  ∃ b a, Read L x.main (some b) a ∧
    Add L a x.rear (item d x.slot b) y.main y.rear ∧ y.slot=(x.slot+1)%d.size

def Seen (L : Film) (test : Test) (x : Rig) :=
  ∃ b a, Read L x.main b a ∧ test x.slot b

def Tracks {p : Program} (L : Film) (x : Rig) (v : Config p) :=
  x.slot=v.phase.val ∧ ∃ n, v.phase=phase p (3*n) ∧ Docked p L x.main x.rear n v.tape

variable {L : Film} {p : Program} {a b : Cursor} {x y z : Rig} {r : Option Bool}
variable {v : Config p} {d : Device} {test : Test}

theorem Read.forward (g : Read L a r b) (e : a.ray< -2) : a.time<b.time ∧ b.ray<a.ray := by
  cases g with
  | one f =>
    have h := Link.forward f e
    exact ⟨h.1,h.2.1⟩
  | zero f h | empty f h =>
    have u := Link.forward f e
    have l := Link.forward h (by omega)
    omega

theorem Command.unique (g : Command L d x y) (f : Command L d x z) : y=z := by
  obtain ⟨b,a,r,h,q⟩ := g
  obtain ⟨b',a',r',h',q'⟩ := f
  obtain ⟨e,rfl⟩ := r.unique r'
  obtain rfl := Option.some.inj e
  obtain ⟨m,n⟩ := h.unique h'
  cases y;cases z
  exact (Rig.mk.injEq ..).mpr ⟨m,n,q.trans q'.symm⟩

theorem Command.forward (g : Command L d x y) (e : x.main.ray< -2) (u : x.rear.ray< -2) :
    x.main.time<y.main.time ∧ y.main.ray<x.main.ray ∧
      x.rear.time≤y.rear.time ∧ y.rear.ray≤x.rear.ray := by
  obtain ⟨b,a,r,h,q⟩ := g
  have m := r.forward e
  have n := h.forward u
  omega

theorem Tracks.read (h : Tracks L x v) : ∃ a, Read L x.main v.tape.head? a := by
  obtain ⟨_,n,_,f⟩ := h
  cases e : v.tape with
  | nil =>
    rw [e] at f
    obtain ⟨a,g,_⟩ := vacant f.front
    exact ⟨a,g⟩
  | cons b w =>
    rw [e] at f
    obtain ⟨a,g,_⟩ := f.drop
    exact ⟨a,g⟩

theorem Tracks.seen (h : Tracks L x v) : Seen L test x ↔ verdict test v := by
  obtain ⟨a,f⟩ := h.read
  constructor
  · rintro ⟨b,c,g,z⟩
    rwa [(g.unique f).1,h.1] at z
  intro z
  exact ⟨_,a,f,h.1.symm ▸ z⟩

theorem Tracks.command (h : Tracks L x v) (g : ¬halted v) :
    ∃ y, Command L (device p) x y := by
  obtain ⟨_,n,_,f⟩ := h
  cases e : v.tape with
  | nil => exact False.elim (g e)
  | cons b w =>
    rw [e] at f
    obtain ⟨a,r,k⟩ := f.drop
    obtain ⟨b',c',j,_⟩ := k.append (item (device p) x.slot b)
    exact ⟨⟨b',c',(x.slot+1)%p.size⟩,b,a,r,j,rfl⟩

theorem Tracks.advance (h : Tracks L x v) (g : Command L (device p) x y) :
    Tracks L y (next v) := by
  obtain ⟨e,n,t,f⟩ := h
  obtain ⟨b,a,r,k,q⟩ := g
  cases v with
  | mk i w =>
    dsimp only at e t f
    subst i
    cases w with
    | nil =>
      obtain ⟨_,u,_⟩ := vacant f.front
      have := (r.unique u).1
      contradiction
    | cons c w =>
      obtain ⟨a',u,m⟩ := f.drop
      obtain ⟨z,rfl⟩ := r.unique u
      obtain rfl := Option.some.inj z
      rw [e,instruction] at k
      obtain ⟨b',c',g',v'⟩ := m.append (production p (3*n) b)
      obtain ⟨rfl,rfl⟩ := k.unique g'
      have turn : next (Config.mk (phase p (3*n)) (b::w))=
          Config.mk (phase p (3*(n+1))) (w++production p (3*n) b) := by
        rw [Nat.mul_succ]
        cases b <;> simp [next,production] <;> exact Fin.ext (Queue.rotation ..)
      rw [turn]
      refine ⟨?_,n+1,rfl,v'⟩
      rw [q,e,Nat.mul_succ]
      exact Queue.rotation p (3*n)

end Rule30.ForwardTandem
