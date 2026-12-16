import Rule30.CopperGuardCarrierInstall
import Rule30.CopperGuardCycle

/-!
Two packets represent an address, with distinct codes for zero,
one, the delimiter and unused space. This is a transport encoding
of a supplied tape. Generating a live write remains separate.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
open Siren (Cell Tape)

def channels : Option Cell → Nat → Letter
  | none, _ => empty
  | some none, k => (decide (k=0),false)
  | some (some b), k => (false,if k=0 then true else b)

def bank (u : Tape) : Stream :=
  fun i => if i<0 then empty else channels u[i.toNat/2]? (i.toNat%2)

def load (u : Tape) := sheet (bank u) 0

theorem patch (u : Tape) (i : Int) (h : i≤ -96*(u.length:Int) ∨ 0<i) :
    load u i=install [] i := by
  have e : bank u (-i/48)=labels [] (-i/48) := by
    by_cases b : -i/48<0
    · simp [bank,b,labels]
    simp [bank,b,labels,List.getElem?_eq_none (show u.length≤(-i/48).toNat/2 by omega),channels]
  rw [load,install,sheet,sheet,e]

theorem even (u : Tape) (n : Nat) :
    bank u ↑(2*n)=channels u[n]? 0 := by
  rw [bank,if_neg (by omega),show (↑(2*n):Int).toNat=2*n by omega,show 2*n/2=n by omega,show 2*n%2=0 by omega]

theorem odd (u : Tape) (n : Nat) :
    bank u ↑(2*n+1)=channels u[n]? 1 := by
  rw [bank,if_neg (by omega),show (↑(2*n+1):Int).toNat=2*n+1 by omega,show (2*n+1)/2=n by omega,
    show (2*n+1)%2=1 by omega]

def read (x : Row) (n : Nat) : Option Cell :=
  if run x (96*n) 0 then some none else
    if run x (96*n+24) 0 then some (some (run x (96*n+72) 0)) else none

theorem recover (u : Tape) (n : Nat) : read (load u) n=u[n]? := by
  have e : run (load u) (96*n) 0=(bank u ↑(2*n)).1 := by
    have k := flagCell (bank u) ↑(2*n) (96*n) (by omega)
    rwa [show (↑(96*n):Int)-48*↑(2*n)=0 by omega] at k
  rw [read,e,load,show 96*n+24=48*(2*n)+24 by omega,payload,
    show 96*n+72=48*(2*n+1)+24 by omega,payload,even,odd]
  rcases u[n]? with _|⟨_|b⟩ <;> rfl

theorem unique (u v : Tape) (h : load u=load v) : u=v := by
  apply List.ext_getElem?
  intro n
  rw [←recover,←recover v,h]

theorem marked (u : Tape) (t : Nat) :
    listen (load u) t=true ↔ ∃ n : Nat, t=96*n+9 ∧ u[n]?=some none := by
  rw [listen,load,zero]
  constructor
  · rintro ⟨k,rfl,h⟩
    rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with a|a
    · rw [a,even] at h
      refine ⟨k/2,by omega,?_⟩
      exact (show ∀ z : Option Cell, (channels z 0).1=true → z=some none by
          intro z;rcases z with _|⟨_|b⟩ <;> simp [channels,empty]) _ h
    rw [a,odd] at h
    exact False.elim ((show ∀ z : Option Cell, (channels z 1).1≠true by
          intro z;rcases z with _|⟨_|b⟩ <;> simp [channels,empty]) _ h)
  rintro ⟨n,rfl,h⟩
  exact ⟨2*n,by omega,by rw [even,h];rfl⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
