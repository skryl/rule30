import Rule30.PentaShadeOrigin

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

def instant (p : CTS.Program) (q : Panel) (w z : Word) (k : Nat) :=
  base w.length+Veil.readAt (clock p q w z k)

theorem contact (q : Panel) (z : Word) (h : line p w k≠[]) :
    ∃a,instant p q w z k = 2^(rank k)*a := by
  let s := start q w z
  let M := Veil.mask q w.length s
  have l := loaded q w z
  have u := Veil.earlier_live p w k h
  have f := (Veil.layout p q w l k u).1
  obtain ⟨e,g⟩ := Veil.certified p q w l k u
  rw [instant,alignment,Veil.readAt,f,g]
  obtain ⟨d,v,j⟩ := List.exists_cons_of_ne_nil h
  rw [j] at e ⊢
  obtain ⟨a,b,_⟩ := Veil.balance (w.length-k) (Veil.drop M k) d v
    (fun h => e.head (by omega))
  refine ⟨a,?_⟩
  rw [←Nat.add_assoc,Nat.add_comm (base _),Veil.phase,←Nat.mul_succ,
    Nat.succ_eq_add_one,b,Veil.scale,Nat.mul_comm (2:Nat) (8^k),Nat.mul_assoc]

def select (p : CTS.Program) (q : Panel) (w z : Word) (k : Nat) :=
  decide (instant p q w z k/2^(rank k)%2=1)

theorem bit (q : Panel) (z : Word) (h : line p w k≠[]) :
    (carrier q (seed q w z) k ^^ select p q w z k)=(line p w k).head?.getD false := by
  have e := source q z h
  obtain ⟨a,l⟩ := contact q z h
  change q.after (row q w z) (instant p q w z k) _=_ at e
  rw [l,row,q.clock,q.stride] at e
  rw [select,l,Nat.mul_div_cancel_left a (Nat.two_pow_pos _)]
  exact e

theorem initial (q : Panel) (z : Word) (h : line p w k≠[]) (l : k<w.length) :
    select p q w z k=false := by
  have a := (Veil.certified p q w (loaded q w z) k (Veil.earlier_live p w k h)).1
  obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil h
  rw [e] at a
  have g := a.head l
  rw [start,literal] at g
  have f := bit q z h
  rw [g,e] at f
  cases d <;> simpa using f

end Rule30.Penta.Shade
