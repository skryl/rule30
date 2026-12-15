import Rule30.ForwardDuetWrite

/-!
The actual controller sees the table, a finite slot and the
current decisions. The orbit coordinates of the two pairs
occur only in the simulation invariant.
-/
namespace Rule30.ForwardDuet
open Rotor.Front.Pair.Compass
open Queue (data)
open Queue.Echo (Test verdict)
open CTS (Program Config next halted)
open ForwardSlice (Device device)
open ForwardTandem (Film Tracks item)

structure State where
  front : Row
  rear : Row
  slot : Nat

def Move (d : Nat) (table : Device) (x y : State) :=
  ∃ b z, Observe d x.front (some b) z ∧
    Write d (item table x.slot b) x.rear z y.rear y.front ∧
    y.slot=(x.slot+1)%table.size

def Seen (d : Nat) (test : Test) (x : State) :=
  ∃ b z, Observe d x.front b z ∧ test x.slot b

def Active {p : Program} (L : Film) (x : State) (v : Config p) :=
  ∃ a b, Tracks L ⟨a,b,x.slot⟩ v ∧ Ready p L a x.front ∧ Ready p L b x.rear

variable {p : Program} {L : Film} {v : Config p} {x y z : State} {test : Test}

theorem Move.unique {d : Nat} {table : Device} (h : Move d table x y) (g : Move d table x z) :
    y=z := by
  obtain ⟨b,c,f,i,j⟩ := h
  obtain ⟨b',c',f',i',j'⟩ := g
  obtain ⟨e,rfl⟩ := f.unique f'
  obtain rfl := Option.some.inj e
  obtain ⟨r,s⟩ := i.unique i'
  cases y;cases z
  exact (State.mk.injEq ..).mpr ⟨s,r,j.trans j'.symm⟩

theorem Active.read (h : Active L x v) :
    ∃ z, Observe (data p).length x.front v.tape.head? z := by
  obtain ⟨_,_,t,f,_⟩ := h
  obtain ⟨_,r⟩ := t.read
  obtain ⟨z,g,_⟩ := f.see r
  exact ⟨z,g⟩

theorem Active.seen (h : Active L x v) :
    Seen (data p).length test x ↔ verdict test v := by
  obtain ⟨z,g⟩ := h.read
  obtain ⟨_,_,t,_,_⟩ := h
  have e : x.slot=v.phase.val := t.1
  constructor
  · rintro ⟨_,_,f,k⟩
    rwa [(f.unique g).1,e] at k
  intro u
  exact ⟨_,z,g,e.symm ▸ u⟩

theorem Active.next (h : Active L x v) (e : ¬halted v) :
    ∃ y, Move (data p).length (device p) x y ∧ Active L y (CTS.next v) := by
  obtain ⟨a,b,t,f,g⟩ := h
  obtain ⟨q,j⟩ := t.command e
  have k := t.advance j
  obtain ⟨i,c,m,o,v⟩ := j
  obtain ⟨z,r,l⟩ := f.see m
  obtain ⟨_,_,s⟩ := k.2
  obtain ⟨w,y,h',u',v'⟩ := l.append g o s.front
  exact ⟨⟨w,y,q.slot⟩,⟨i,z,r,h',v⟩,q.main,q.rear,k,u',v'⟩

theorem Active.advance (h : Active L x v) (g : Move (data p).length (device p) x y) :
    Active L y (CTS.next v) := by
  have e : ¬halted v := by
    intro f
    obtain ⟨z,u⟩ := h.read
    obtain ⟨_,_,r,_⟩ := g
    have o := (u.unique r).1
    rw [f] at o
    contradiction
  obtain ⟨q,k,l⟩ := h.next e
  rw [g.unique k]
  exact l

end Rule30.ForwardDuet
