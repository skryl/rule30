import Rule30.ForwardRhythmRead

/-!
The setup scan uses unshifted Queue openings. The working scan
uses a shift by 128 rear units. In both scans an empty word reads
as a tentative zero followed by a distinguished stop contact one
rank deeper. This extra contact provides the write marker.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (data launch)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk AtLevel level scale stage depth)

def base (late : Bool) := if late then 128 else 0
def point (late : Bool) (n : Nat) (w : Word) := base late*scale n w+stage n w
def last (late : Bool) (n : Nat) := (base late+12)*unit n

theorem empty_scale (n : Nat) : scale n []=unit n := by simp [scale,level,Queue.limit,unit]

theorem point_level (late : Bool) (n : Nat) (w : Word) :
    AtLevel (point late n w) (depth n w) := by
  have z := ForwardBounce.point_depth false n w
  change AtLevel (stage n w) (depth n w) at z
  cases late
  · simpa [point,base] using z
  have b : depth n w≤level n w+6 := by
    unfold depth level Queue.limit
    split <;> omega
  obtain ⟨m,e⟩ := z
  let k := level n w+6-depth n w
  have h : 128*scale n w=2^(depth n w)*(2^k*2) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,
      show depth n w+k=level n w+6 by unfold k;omega,
      Nat.pow_add,show 2^6=64 from rfl,scale];omega
  refine ⟨2^k+m,?_⟩
  rw [point,base,if_pos rfl,h,e,←Nat.mul_add]
  congr 1
  omega

theorem jump (late b : Bool) (n : Nat) (w : Word) :
    point late n (b::w)+(8*unit n+if b then 0 else 2*unit n)=point late (n+1) w := by
  rw [point,point,scale,scale,ForwardBounce.level_pop,stage,stage,
    show 2^(3*(n+1))=8*unit n from eight _,Nat.mul_succ,←Queue.pop (3*n) b]
  cases b <;> simp [Queue.skip,Nat.pow_succ,unit] <;> omega

theorem drain (late : Bool) (n : Nat) :
    point late n []+(8*unit n+2*unit n)=last late n := by
  rw [point,empty_scale,stage,Queue.vacant,last,unit,Nat.add_mul]
  omega

theorem last_level (late : Bool) (n : Nat) : AtLevel (last late n) (3*n+2) := by
  refine ⟨if late then 17 else 1,?_⟩
  rw [last,unit,Nat.pow_add,show 2^2=4 from rfl]
  cases late <;> simp [base] <;> omega

structure Active (p : Program) (O : Nat) (late : Bool) (n : Nat) (w : Word)
    (a : Desk) (i : Int) : Prop where
  ready : Ready p O a
  date : O+a.time=point late n w
  clock : i=width (data p).length n

structure End (p : Program) (O : Nat) (late : Bool) (n : Nat)
    (a : Desk) (i : Int) : Prop where
  ready : Ready p O a
  date : O+a.time=last late n
  clock : i=width (data p).length (n+1)

variable {p : Program} {O n : Nat} {late b : Bool} {w : Word} {a : Desk} {i : Int}

theorem Active.pop (f : Active p O late n (b::w) a i) :
    ∃ e, Read (data p).length a i e ∧ e.bit=some b ∧ e.long=8*unit n ∧
      ForwardEdge.At p O e.port (depth n (b::w)) (point late n (b::w)) ∧
      Active p O late (n+1) w (e.out (data p).length) e.clock := by
  rw [f.clock]
  have g := point_level late n (b::w)
  have l := point_level late (n+1) w
  have d : 3*(n+1)≤depth (n+1) w := by unfold depth;split <;> omega
  have s := jump late b n w
  cases b
  · obtain ⟨e,q,r,u,v,c,h⟩ := low f.ready f.date (n:=n) g
    rw [if_neg (by decide),←u,←v] at s
    obtain ⟨m,k⟩ := reach r s l (by omega)
    exact ⟨e,q,h,u,r,m,k,c⟩
  obtain ⟨e,q,r,u,v,c,h⟩ := high f.ready f.date (n:=n) (by rw [←Nat.mul_succ];exact g)
  rw [if_pos rfl,←u,←v] at s
  obtain ⟨m,k⟩ := reach r s l (by omega)
  exact ⟨e,q,h,u,r,m,k,c⟩

theorem Active.drain (f : Active p O late n [] a i) :
    ∃ e, Read (data p).length a i e ∧ e.bit=some false ∧ e.long=8*unit n ∧
      ForwardEdge.At p O e.port (3*n+1) (point late n []) ∧
      End p O late n (e.out (data p).length) e.clock := by
  rw [f.clock]
  obtain ⟨e,q,r,u,v,c,h⟩ := low f.ready f.date (n:=n) (point_level ..)
  have s := ForwardRhythm.drain late n
  rw [←u,←v] at s
  obtain ⟨m,k⟩ := reach r s (last_level late n) (by omega)
  exact ⟨e,q,h,u,r,m,k,c⟩

theorem End.stop (f : End p O late n a i) :
    ∃ e, Read (data p).length a i e ∧ e.bit=none ∧ e.long=8*unit (n+1) ∧
      e.short=2*unit (n+1) ∧ ForwardEdge.At p O e.port (3*n+2) (last late n) ∧
      e.clock=width (data p).length (n+2) := by
  rw [f.clock]
  obtain ⟨e,q,r,u,v,c,h⟩ := halt f.ready f.date (last_level ..)
  exact ⟨e,q,h,u,v,r,c⟩

end Rule30.ForwardRhythm
