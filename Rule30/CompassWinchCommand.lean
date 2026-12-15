import Rule30.CompassWinchWrite

/-!
The cyclic program slot advances one step even when the physical
opening exponent increases by more. The two indices are independent.
Every command starts from the same two cells at which the previous
command ended.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

open Queue (launch code data production)
open Queue.Echo (Test verdict)
open Pulse (Word)
open CTS (Program Config initial halted next)
open ForwardBounce (Desk stage)
open ForwardSlice (Device device)
open ForwardTandem (item)
open Trident (Bank Read)

structure State where
  pair : Desk
  markers : Bank
  slot : Nat

def Command (d : Nat) (p : Device) (x y : State) :=
  ∃ bit b v, Read d x.pair x.markers (some bit) b v ∧
    Write d (item p x.slot bit) b v y.pair y.markers ∧
    y.slot=(x.slot+1)%p.size

def Seen (d : Nat) (test : Test) (x : State) :=
  ∃ bit b v, Read d x.pair x.markers bit b v ∧ test x.slot bit

def Tracks {p : Program} (w : Word) (x : State) (f : Config p) :=
  x.slot=f.phase.val ∧ Good p w x.pair x.markers ∧
    ∃ k n, f.phase=Queue.phase p (3*k) ∧ k≤n ∧ launch 0 w+x.pair.time=stage n f.tape

variable {d : Nat} {table : Device} {p : Program} {w : Word} {f : Config p}
  {x y z : State} {test : Test}

theorem Command.unique (a : Command d table x y) (b : Command d table x z) : y=z := by
  obtain ⟨_,_,_,u,j,l⟩ := a
  obtain ⟨_,_,_,u',j',l'⟩ := b
  obtain ⟨e,rfl,rfl⟩ := read_unique u u'
  obtain rfl := Option.some.inj e
  obtain ⟨q,k⟩ := j.unique j'
  cases y
  cases z
  exact (State.mk.injEq ..).mpr ⟨q,k,l.trans l'.symm⟩

theorem tracks (p : Program) (w : Word) :
    Tracks w ⟨base p w,Trident.initial (width p),0⟩ (initial p w) :=
  ⟨rfl,start p w,0,0,Fin.ext (by simp [initial,Queue.phase]),Nat.le_refl _,rfl⟩

theorem Tracks.read (a : Tracks w x f) :
    ∃ b v, Read (width p) x.pair x.markers f.tape.head? b v := by
  obtain ⟨_,g,_,n,_,_,h⟩ := a
  cases q : f.tape with
  | nil =>
    rw [q] at h
    obtain ⟨_,_,r,_⟩ := g.empty h
    exact ⟨_,_,r⟩
  | cons bit z =>
    rw [q] at h
    obtain ⟨_,_,r,_⟩ := g.pop h
    exact ⟨_,_,r⟩

theorem Tracks.seen (a : Tracks w x f) :
    Seen (width p) test x ↔ verdict test f := by
  obtain ⟨_,_,r⟩ := a.read
  constructor
  · rintro ⟨_,_,_,q,g⟩
    rwa [(read_unique q r).1,a.1] at g
  intro g
  exact ⟨_,_,_,r,a.1.symm ▸ g⟩

theorem Tracks.step (a : Tracks w x f) (g : ¬halted f) :
    ∃ y, Command (width p) (device p) x y ∧ Tracks w y (next f) := by
  obtain ⟨q,h,k,n,j,u,r⟩ := a
  cases f with
  | mk i l =>
    dsimp only at q j r
    subst i
    cases l with
    | nil => exact False.elim (g rfl)
    | cons bit l =>
      obtain ⟨b,v,f,c,e⟩ := h.pop r
      let z := production p (3*k) bit
      obtain ⟨y,t,m,o,w',A,U⟩ := c.write e z
      have turn : next (Config.mk (Queue.phase p (3*k)) (bit::l))=
          Config.mk (Queue.phase p (3*(k+1))) (l++z) := by
        unfold z
        rw [Nat.mul_succ]
        cases bit <;> simp [next,production] <;> exact Fin.ext (Queue.rotation ..)
      rw [turn]
      refine ⟨⟨y,t,(x.slot+1)%p.size⟩,⟨bit,b,v,f,?_,rfl⟩,?_,w',k+1,m,rfl,by omega,A⟩
      · rw [q,ForwardTandem.instruction]
        exact o
      rw [q,Nat.mul_succ]
      exact Queue.rotation p (3*k)

theorem Tracks.advance (a : Tracks w x f) (g : Command (width p) (device p) x y) :
    Tracks w y (next f) := by
  have c : ¬halted f := by
    intro e
    obtain ⟨_,_,r⟩ := a.read
    obtain ⟨_,_,_,z,_⟩ := g
    have l := (read_unique r z).1
    rw [e] at l
    contradiction
  obtain ⟨_,u,h⟩ := a.step c
  rw [g.unique u]
  exact h

end Rule30.Rotor.Front.Pair.Compass.Winch
