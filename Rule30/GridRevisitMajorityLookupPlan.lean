import Rule30.GridRevisitMajorityLookupGate

/-!
A serial lookup table. Each record supplies two fresh literals, then increments their OR and undoes that increment. The quotient entering the next record stays constant.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

def record := [set,join,Signed.add,subtract]
def table : Nat → List Op
  | 0 => []
  | m+1 => table m ++ record

def start (p : List Op) (j : Nat) := p ++ table j
def fetch (p : List Op) (j : Nat) := start p j ++ [set]
def combine (p : List Op) (j : Nat) := fetch p j ++ [join]
def use (p : List Op) (j : Nat) := combine p j ++ [Signed.add]

theorem sizes (p : List Op) (m : Nat) :
    (start p m).length=p.length+4*m ∧ (fetch p m).length=p.length+4*m+1 ∧
    (combine p m).length=p.length+4*m+2 ∧ (use p m).length=p.length+4*m+3 := by
  have z : (table m).length=4*m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [table,record,Nat.mul_succ,ih]
  simp [use,combine,fetch,start,z,Nat.add_assoc]

theorem successor (p : List Op) (j : Nat) : start p (j+1)=use p j ++ [subtract] := by
  simp [start,use,combine,fetch,table,record]

def input (p : List Op) (u d e : Input) (i : Nat) :=
  if i<p.length then u i
  else if (i-p.length)%4=0 then d ((i-p.length)/4)
  else if (i-p.length)%4=1 then e ((i-p.length)/4)
  else true

def Valid (p : List Op) (u : Input) (k : Nat) := Safe p u 0 ∧ value p u 0=k

theorem source (l : Safe p u 0) (d e : Input) : Valid p (input p u d e) (value p u 0) := by
  have law {k : Nat} {a v : Input} (f : Safe p a k) (g : ∀i<p.length,v i=a i) :
      Safe p v k ∧ value p v k=value p a k := by
    clear l
    induction p generalizing k a v with
    | nil => exact ⟨trivial,rfl⟩
    | cons o p ih =>
      rw [Safe,value,value,g 0 (by simp)]
      have q := ih (v:=tailIn v) f.2 (fun i h=>g (i+1) (by simpa))
      exact ⟨⟨f.1,q.1⟩,q.2⟩
  exact law l (fun i h=>if_pos h)

theorem Valid.patch (h : Valid p u k) (o : Op) (b : Bool) (g : u p.length=b)
    (l : o.law b k) : Valid (p++[o]) u (o.next b k) := by
  suffices ∀ (p : List Op) (j : Nat) (a : Input), Safe p a j → value p a j=k → a p.length=b →
      Safe (p++[o]) a j ∧ value (p++[o]) a j=o.next b k from this p 0 u h.1 h.2 g
  intro v
  induction v with
  | nil =>
    intro j a _ w z
    change j=k at w
    subst j
    change a 0=b at z
    exact ⟨⟨by rw [z];exact l,trivial⟩,by change o.next (a 0) k=o.next b k; rw [z]⟩
  | cons c v ih =>
    intro j a r t z
    have f := ih _ (tailIn a) r.2 t z
    exact ⟨⟨r.1,f.1⟩,f.2⟩

theorem one (l : Valid (start p j) (input p u d e) k) :
    Valid (fetch p j) (input p u d e) (number (k/2) (d j)) := by
  have h := l.patch set (d j) (by rw [(sizes p j).1]; unfold input; rw [if_neg (by omega),if_pos (by omega),show (p.length+4*j-p.length)/4=j by omega]) trivial
  rw [(laws _ _).1] at h
  exact h

theorem two (l : Valid (fetch p j) (input p u d e) (number i (d j))) :
    Valid (combine p j) (input p u d e) (number i (d j || e j)) := by
  have h := l.patch join (e j) (by rw [(sizes p j).2.1];unfold input; rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),
                                      show (p.length+4*j+1-p.length)/4=j by omega]) trivial
  rw [(laws _ _).2,lowBit,show number i (d j)/2=i by
      unfold number;cases d j <;> simp <;> omega] at h
  exact h

theorem three (l : Valid (combine p j) (input p u d e) k) :
    Valid (use p j) (input p u d e) (k+1) := by
  have h := l.patch Signed.add true (by rw [(sizes p j).2.2.1]; unfold input; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)])
    (by simp [Signed.add,arithmetic,legal])
  rw [(operations _ _).1] at h
  exact h

theorem four (l : Valid (use p j) (input p u d e) (k+1)) :
    Valid (start p (j+1)) (input p u d e) k := by
  have h := l.patch subtract true (by rw [(sizes p j).2.2.2];unfold input; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)])
    ((operations _ _).2.2.1.mpr (by simp))
  rw [(operations _ _).2.1,show true.toNat=1 by rfl,Nat.add_sub_cancel] at h
  rw [successor];exact h

theorem receives (l : Safe p u 0) (d e : Input) (j : Nat) :
    Valid (fetch p j) (input p u d e) (number (value p u 0/2) (d j)) := by
  induction j with
  | zero => exact one (by simpa [start,table] using source l d e)
  | succ j ih =>
    have h := one (four (three (two ih)))
    rw [show number (value p u 0/2) (d j || e j)/2=value p u 0/2 by
      unfold number;cases (d j || e j) <;> simp <;> omega] at h
    exact h

end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
