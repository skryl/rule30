import Rule30.GridRevisitMajorityLookupControl

/-!
A fixed coordinate for table access. A 26-pulse stride exactly cancels the 312-cell drift of successive records.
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

namespace Station
def date (p : List Op) (j : Nat) := 201+168*p.length+984*j
def origin (m : Nat) : Int := 78*↑(4*m-1:Nat)
def board (p : List Op) (m : Nat) (u d e : Input) : Row :=
  HiddenTile.Fir.view (row p m u d e) (origin m)
def probe (x : Row) (t r k : Nat) := Rule30.run x (t+168*r+k) (↑k-78*↑r)

theorem sample (h : Valid v (input p u d e) k) {q : List Op} {r : Nat}
    (f : start p m=v++q) (n : v.length=p.length+4*j+1+r) (w : 52*j≤k) :
    let y := probe (board p m u d e) (date p j) r
    y 0=decide (52*j<k) ∧ y 4=decide (k<52*j+2) := by
  have a := Script.read q h.1 (26*j) (by rw [h.2];omega)
  have b := Script.endPair q h.1 (26*j) (by rw [h.2];omega)
  rw [h.2,←f,show 2*(26*j)=52*j by omega] at a b
  have l := (sizes p m).1
  rw [f,List.length_append] at l
  have t : date p j+168*r=Script.date v.length+12*(26*j) := by unfold date Script.date;omega
  have z (i : Nat) : origin m+(↑i-78*↑r)=78*↑q.length+12*↑(26*j:Nat)+↑i := by unfold origin;omega
  dsimp only [probe,board,row]
  rw [t,HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view_run,
    HiddenTile.Fir.view,z,z]
  exact ⟨by simpa using a,b⟩

theorem all (l : Safe p u 0) (d e : Input) (w : j<m) (a : 26*j≤address p u) :
    let i := address p u
    let y := probe (board p m u d e) (date p j)
    y 0 0=decide (52*j<number i (d j)) ∧ y 0 4=decide (number i (d j)<52*j+2) ∧
    y 1 0=decide (52*j<number i (d j || e j)) ∧ y 1 4=decide (number i (d j || e j)<52*j+2) ∧
    y 2 0=decide (52*j<number i (d j || e j)+1) ∧ y 2 4=decide (number i (d j || e j)+1<52*j+2) := by
  obtain ⟨v,x,y,z⟩ := tails p w
  obtain ⟨_,n,b,c⟩ := sizes p j
  have h := receives l d e j
  unfold address at a
  obtain ⟨q,f⟩ := sample (r:=0) h (by rw [List.append_assoc] at x;exact x) n (by unfold number;omega)
  obtain ⟨g,t⟩ := sample (r:=1) (two h) (by rw [List.append_assoc] at y;exact y) b (by unfold number;omega)
  exact ⟨q,f,g,t,sample (r:=2) (three (two h)) (by rw [List.append_assoc] at z;exact z) c
            (by unfold number;omega)⟩

def passive (x : Row) (t : Nat) :=
  let y := probe x t
  y 0 0=true ∧ y 0 4=false ∧ y 1 0=true ∧ y 1 4=false ∧ y 2 0=true ∧ y 2 4=false

def reply (x : Row) (t : Nat) (b a : Bool) :=
  let y := probe x t
  y 0 0=b ∧ y 0 4=true ∧ y 1 0=(b || a) ∧ y 1 4=true ∧
    y 2 0=true ∧ y 2 4=(!(b || a))

theorem earlier (l : Safe p u 0) (d e : Input) (w : j<m) (a : 26*j<address p u) :
    passive (board p m u d e) (date p j) := by
  obtain ⟨x,g,t,r,f,b⟩ := all l d e w (Nat.le_of_lt a)
  dsimp only [passive]
  rw [x,g,t,r,f,b]
  simp [number]
  omega

theorem selected (l : Safe p u 0) (d e : Input) (w : j<m) (a : 26*j=address p u) :
    reply (board p m u d e) (date p j) (d j) (e j) := by
  obtain ⟨x,g,t,r,f,b⟩ := all l d e w (Nat.le_of_eq a)
  dsimp only [reply]
  rw [x,g,t,r,f,b,←a]
  generalize d j=s, e j=z
  cases s <;> cases z <;> simp [number] <;> omega

end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
