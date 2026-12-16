import Rule30.QueueVetoRekeyFrame

/-! Every change of later masks alters the selected physical
appointment by a whole number of periods of its own moving ray. -/
namespace Rule30.QueueVeto.Rekey
open Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem cross (m k : Nat) (M N : Key) (d : Bool) (v : Word) (g : M k=N k) :
    ∃a b, face m k M (d::v)+period k*a=face m k N (d::v)+period k*b := by
  let A (p : Key) := paint (m-k-1) (tail (drop p k)) v
  have z (p : Key) :
      face m k p (d::v)+base m=
        8^k*digit (m-k) (drop p k) d+period k*(2*A p)+8^k*base (m-k) := by
    rw [phase,paint,Nat.mul_add,Nat.mul_add]
    have e : 8^k*(8*A p)=period k*(2*A p) := by
      rw [period,Nat.mul_comm 4, Nat.mul_assoc,←Nat.mul_assoc 4]
    rw [←e]
  have u := z M
  have w := z N
  rw [digit,drop_apply,g] at u
  rw [digit,drop_apply] at w
  exact ⟨2*A N,2*A M,by omega⟩

variable {p : CTS.Program} {w : Word} {q : Panel} {s K k : Nat} {y : Row}

def residue (p : CTS.Program) (q : Panel) (w : Word) (s k : Nat) :=
  readAt (opening p q (q.stream s) w.length k)%period k

theorem equivalent (known : Loaded q w s) (kept : Past.Retains q (q.stream s) y K)
    (l : k≤K) (active : line p w k≠[]) :
    readAt (opening p q y w.length k)%period k=residue p q w s k := by
  have past := earlier_live p w k active
  obtain ⟨M,h,r⟩ := schedule known kept l past
  obtain ⟨g,u⟩ := certified p q w known k past
  have b := (dimensions known kept l past).1
  have c := (layout p q w known k past).1
  obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil active
  rw [residue,readAt,readAt,b,c,r,u,e]
  obtain ⟨i,j,f⟩ := cross w.length k M (mask q w.length s) d v (h k l)
  rw [←Nat.add_mul_mod_self_left _ (period k) i,Nat.add_right_comm,f,
    Nat.add_right_comm,Nat.add_mul_mod_self_left]

theorem repeatRay (q : Panel) (s k u : Nat) :
    q.after (q.stream s) (u%period k) (q.tap (rank k))=
      q.after (q.stream s) u (q.tap (rank k)) := by
  have h : u%period k+period k*(u/period k)=u := Nat.mod_add_div ..
  have z : period k=2^(rank k+1) := by rw [period,Nat.pow_succ,scale];omega
  rw [q.clock,q.clock]
  conv => rhs; rw [←h,←Nat.add_assoc,z]
  rw [z]
  exact (q.periodic _ _ _ _ (q.decreasing (Nat.lt_succ_self _))).symm

theorem retry (known : Loaded q w s) (kept : Past.Retains q (q.stream s) y K)
    (l : k≤K) (active : line p w k≠[]) (u : Nat) (z : u%period k=residue p q w s k) :
    q.after y u (q.tap (rank k))=head q y (opening p q y w.length k) := by
  rw [head,(dimensions known kept l (earlier_live p w k active)).1,kept _ l,kept _ l,
    ←repeatRay q s k u,←repeatRay q s k (readAt _),equivalent known kept l active,z]

end Rule30.QueueVeto.Rekey
