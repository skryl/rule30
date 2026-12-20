import Rule30.GridRevisitMajorityLookupPlan

/-!
The first marked record in an ordinary orbit is indexed by the generated quotient. It combines its selected bit with a second pin and physically increments the result.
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

def row (p : List Op) (m : Nat) (u d e : Input) := Script.row (start p m) (input p u d e)
def tick (p : List Op) (j : Nat) := Script.date (p.length+4*j+1)+12*j
def site (m j : Nat) : Int := 78*↑(4*m-(4*j+1):Nat)+12*↑j
def read (x : Row) (p : List Op) (m j r t : Nat) :=
  Rule30.run x (tick p j+168*r+t) (site m j-78*↑r+↑t)
def address (p : List Op) (u : Input) := value p u 0/2

theorem tails (p : List Op) (w : j<m) :
    ∃v, start p m=fetch p j++[join,Signed.add,subtract]++v ∧
      start p m=combine p j++[Signed.add,subtract]++v ∧
      start p m=use p j++[subtract]++v := by
  have split (i k : Nat) : table (i+k)=table i++table k := by
    induction k with
    | zero => simp [table]
    | succ k ih => rw [Nat.add_succ,table,ih,table,List.append_assoc]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show j+1≤m by omega)
  exact ⟨table r,by simp [start,split,table,record,fetch,combine,use]⟩

theorem probe (h : Valid v (input p u d e) k) {q : List Op} {r : Nat}
    (f : start p m=v++q) (n : v.length=p.length+4*j+1+r) (w : 2*j≤k) :
    let y := read (row p m u d e) p m j r
    y 0=decide (2*j<k) ∧ y 4=decide (k<2*j+2) := by
  have a := Script.read q h.1 j (by rw [h.2];exact w)
  have b := Script.endPair q h.1 j (by rw [h.2];exact w)
  rw [h.2,←f] at a b
  have l := (sizes p m).1
  rw [f,List.length_append] at l
  have t : tick p j+168*r=Script.date v.length+12*j := by unfold tick Script.date;omega
  have z : site m j-78*↑r=78*↑q.length+12*↑j := by unfold site;omega
  dsimp only [read,row]
  rw [t,z]
  exact ⟨by simpa using a,b⟩

theorem lines (l : Safe p u 0) (d e : Input) (w : j<m) (a : j≤address p u) :
    let i := address p u
    let y := read (row p m u d e) p m j
    y 0 0=decide (2*j<number i (d j)) ∧ y 0 4=decide (number i (d j)<2*j+2) ∧
    y 1 0=decide (2*j<number i (d j || e j)) ∧ y 1 4=decide (number i (d j || e j)<2*j+2) ∧
    y 2 0=decide (2*j<number i (d j || e j)+1) ∧ y 2 4=decide (number i (d j || e j)+1<2*j+2) := by
  obtain ⟨v,x,y,z⟩ := tails p w
  obtain ⟨_,n,b,c⟩ := sizes p j
  have h := receives l d e j
  unfold address at a
  exact ⟨(probe (r:=0) h (by rw [List.append_assoc] at x;exact x) n (by unfold number;omega)).1,
         (probe (r:=0) h (by rw [List.append_assoc] at x;exact x) n (by unfold number;omega)).2,
         (probe (r:=1) (two h) (by rw [List.append_assoc] at y;exact y) b (by unfold number;omega)).1,
         (probe (r:=1) (two h) (by rw [List.append_assoc] at y;exact y) b (by unfold number;omega)).2,
          probe (r:=2) (three (two h)) (by rw [List.append_assoc] at z;exact z) c
            (by unfold number;omega)⟩

theorem earlier (l : Safe p u 0) (d e : Input) (w : j<m) (a : j<address p u) :
    let y := read (row p m u d e) p m j
    y 0 0=true ∧ y 0 4=false ∧ y 1 0=true ∧ y 1 4=false ∧ y 2 0=true ∧ y 2 4=false := by
  obtain ⟨x,g,t,r,f,b⟩ := lines l d e w (Nat.le_of_lt a)
  dsimp only
  rw [x,g,t,r,f,b]
  simp [number]
  omega

theorem selected (l : Safe p u 0) (d e : Input) (w : address p u<m) :
    let i := address p u
    let y := read (row p m u d e) p m i
    y 0 0=d i ∧ y 0 4=true ∧ y 1 0=(d i || e i) ∧ y 1 4=true ∧
      y 2 0=true ∧ y 2 4=(!(d i || e i)) := by
  obtain ⟨x,g,t,r,f,b⟩ := lines l d e w (Nat.le_refl _)
  dsimp only
  rw [x,g,t,r,f,b]
  generalize d (address p u)=s, e (address p u)=z
  cases s <;> cases z <;> simp [number] <;> omega

end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
