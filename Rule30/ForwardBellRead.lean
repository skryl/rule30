import Rule30.ForwardBellProbe

/-!
The east-tick residue is the change of strobe colour. The
first change of one in either direction completes a digit.
The head, mark and empty samples are obtained independently
from the three-tick physical column.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Route
open HeadPilot (live)
open Plan (Target)
open Pulse (Word)
open ForwardTandem (Film)
open Duet (slot Slot)
open Sync (age)
open Ring.Peak (gap)
open Crest (unitJump)

inductive Read (L : Film) : Position → Position → Prop
  | hit {x y i} : probe L x y i → unitJump i → Read L x y
  | more {x y z i} : probe L x y i → ¬unitJump i → Read L y z → Read L x z

variable {L : Film} {O s t u j z : Nat} {x y a : Position} {p : Target} {w : Word}

theorem Read.unique (g : Read L x y) (h : Read L x a) : y=a := by
  induction g generalizing a with
  | hit f k =>
    cases h with
    | hit m _ => exact (probe_unique f m).1
    | more m v _ => obtain rfl := (probe_unique f m).2;contradiction
  | more f k _ ih =>
    cases h with
    | hit m _ => obtain rfl := (probe_unique f m).2;contradiction
    | more m _ v => obtain rfl := (probe_unique f m).1;exact ih v

theorem Read.moves (g : Read L x y) : x.h≤y.h ∧ now x+32≤now y := by
  induction g with
  | hit f _ => exact ⟨(Route.moves f).1,(Route.moves f).2.2⟩
  | more f _ _ ih =>
    obtain ⟨u,_,v⟩ := Route.moves f
    omega

theorem follow (f : Traces L O) (g : Ready O x) (v : 0<s) (e : O+x.t=s+t)
    (k : Sync.Read (live s) t u) :
    ∃ y, Read L x y ∧ Ready O y ∧ O+y.t=s+u := by
  induction k generalizing x with
  | @hit t u m h =>
    obtain ⟨b,r,d,w,_⟩ := hop f g
    rw [e] at r w
    rw [(Sync.advance v).mp m,Ring.Peak.subtract] at h
    refine ⟨b,.hit r h,d,?_⟩
    rw [w,←Nat.add_assoc,e,(Sync.advance v).mp m,Nat.add_assoc]
  | @more t u y m h _ ih =>
    obtain ⟨b,r,d,w,_⟩ := hop f g
    rw [e] at r w
    rw [(Sync.advance v).mp m,Ring.Peak.subtract] at h
    have z : O+b.t=s+u := by
      rw [w,←Nat.add_assoc,e,(Sync.advance v).mp m,Nat.add_assoc]
    obtain ⟨c,i,l,j⟩ := ih d z
    exact ⟨c,.more r h i,l,j⟩

theorem pop (f : Traces L O) (g : Ready O x) {b : Bool}
    (e : O+x.t=age p z j (b::w)) :
    ∃ y, Read L x y ∧ Ready O y ∧ O+y.t=age p z (j+1) w := by
  have k := (Sync.digit (p:=p) (z:=z) (j:=j) (w:=w) b
    (r:=0) (.inl rfl) _).mpr rfl
  rw [Nat.zero_add] at k
  rw [←Sync.agePop p z j b w]
  exact follow f g (Sync.agePos ..) e k

def status (L : Film) (i : Slot p) (x : Position) := Trio.read i.odd x.h (L x.t)
def data (L : Film) (i : Slot p) (x : Position) := Trio.head (status L i x)

theorem column (f : Traces L O) (e : O+x.t=age p z j w) :
    status L (slot p j) x=Trio.status (armed p j) w.head? := by
  rw [status,f,e]
  exact Trio.afterDelay p z j w x.h

theorem symbol (f : Traces L O) (e : O+x.t=age p z j w) :
    data L (slot p j) x=w.head? := by
  rw [data,column f e]
  exact (Trio.decode ..).1

theorem marked (f : Traces L O) (e : O+x.t=age p z j w) :
    Trio.marked (status L (slot p j) x)=true ↔ phase p j=p.mark ∧ w.head?=some true := by
  rw [column f e,(Trio.decode ..).2,armed,decide_eq_true_eq]

theorem sampled (r : Row) (a : Slot p) (x : Position) :
    let d := now x+Trio.wait a.odd x.h
    status (fun t => Ruler.frame r (32*t)) a x=Trio.line r d ∧ d+3<now x+32 := by
  dsimp only [status,Trio.read,now]
  rw [←Ruler.add,Trio.physical,Nat.add_assoc]
  have := Trio.short a.odd x.h
  exact ⟨rfl,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Route
