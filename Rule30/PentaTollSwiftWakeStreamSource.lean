import Rule30.PentaTollSwiftWakeStreamSlow

/-!
The same interior source cell in a nonoverlapping batch has all
these consequences. It controls a same-site return two ticks later.
It affects successively deeper slots in later batches. Arbitrarily
late batches also exhibit the entire set of stationary sensitivity
intervals together on two adjacent columns. Every comparison flips
only the original cell at its actual date. The source run is untouched.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Batch
open Center (Edge)
set_option Elab.async false
set_option maxHeartbeats 2200000

def Source (x : Row) (n m k h : Nat) :=
  Pulse (run x (date n m k)) (site n m) h

def comparison (x : Row) (n m k : Nat) :=
  flip (run x (date n m k)) (site n m)

variable {x : Row} {n m k h : Nat}

theorem Source.returns (e : Source x n m k h) (l : 0<h) :
    bit x n m k=true ∧ bit x n m (k+2)=false ∧
      run (comparison x n m k) 2 (site n m)=true := by
  obtain ⟨a,b⟩ := Pulse.immediate e l
  refine ⟨e.1,?_,b⟩
  rw [bit,read,←Nat.add_assoc,run_add]
  exact a

theorem Source.clear (v : Mark x) (n m k : Nat) :
    Clear (run x (date n m k)) (↑(site n m)+↑k+3) := by
  have g := clearAfter v.2.2.2 (date n m k)
  rwa [date,show (3:Int)+↑(site n m+k:Nat)=↑(site n m)+↑k+3 by omega] at g

theorem Source.higher (e : Source x n m k h) (v : Mark x) (l : k+2*h<n)
    (u lo : Nat) (b : u≤h) :
    ∃ r,lo≤r ∧ r<lo+length n ∧ bit x n (m+r) (k+2*u)=true ∧
      run (comparison x n m k) (site n r+2*u) (site n (m+r))=false := by
  obtain ⟨r,a,z,g,f⟩ := Pulse.outgoing e (Source.clear v n m k) l (short n).2.2.2 u lo b
  have add : site n (m+r)=site n m+site n r := Nat.mul_add _ _ _
  refine ⟨r,a,z,?_,?_⟩
  · rw [bit,read,add,Int.natCast_add,
      show site n m+site n r+(k+2*u)=date n m k+(site n r+2*u) by unfold date;omega,run_add]
    exact g
  rw [add,Int.natCast_add]
  exact f

theorem Source.group (e : Source x n m k h) (v : Mark x) (l : k+2*h<n)
    (r s : Nat) (a : 0<s) (u : s≤h) :
    let b := m+length n*r
    ∃ t,s≤t ∧ t<2*s ∧
      station x (site n b) (date n b (k+t))≠
      station (comparison x n m k) (site n b) (site n (length n*r)+t) := by
  obtain ⟨t,q,z,g⟩ := Pulse.repeated e (Source.clear v n m k) l (lag n*r) s a u
  have add : site n (m+length n*r)=site n m+length n*(lag n*r) := by
    rw [site,Nat.mul_add,site,Nat.mul_left_comm (lag n) (length n)]
  refine ⟨t,q,z,?_⟩
  dsimp only
  rw [date,add,show site n (length n*r)=length n*(lag n*r) from Nat.mul_left_comm _ _ _,
    show site n m+length n*(lag n*r)+(k+t)=date n m k+(length n*(lag n*r)+t)
      by unfold date;omega,Int.natCast_add,station,run_add]
  exact g

theorem generated (w : List Bool) (bound h : Nat) :
    ∃ k,bound<k ∧
      let n := k+2*h+1
      (∀ p lo,0<p → p≤bound → ∃ m,lo≤m ∧ m<lo+length (k+1) ∧
        bit (row w) n (m+p) k≠bit (row w) n m k) ∧
      (∀ lo,∃ m,lo≤m ∧ m<lo+length n ∧ Source (row w) n m k h) := by
  obtain ⟨a,e,l⟩ := leftmost w
  let k := (2*↑(bound+2+1:Nat)-a).toNat
  have g : -(↑k:Int)=a-2*↑(bound+2+1:Nat) := by unfold k;omega
  let n := k+2*h+1
  refine ⟨k,by omega,fun p lo z u => ?_,fun lo => ?_⟩
  · exact slow (mark w) e (short n).2.2.2 g p lo z (by omega)
  exact repeatPulse (mark w) e (short n).2.2.2 g h lo

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Batch
