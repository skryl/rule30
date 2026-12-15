import Rule30.CompassBellApertureSevenRotorRoute

/-!
Two scans that differ at one data token rejoin within the first
binary pass through the changed frame. The bound lets later frames
supply further active choices in the same run.
-/
namespace Rule30.Watched.Control.Seven.Edge.Rotor
open Anchor Scan ScanHead Token Tag

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem same {d : Nat} {x : Digit} {c : Configuration} (f : Fires d x c) :
    redirect c (address d x)=CTS.next c := by
  rw [←f.1,redirect]
  rcases c with ⟨p,t⟩
  cases t with
  | nil => exact False.elim (by have := f.2.1;contradiction)
  | cons v t =>
    have h : some v=some true := f.2.1
    cases Option.some.inj h
    rfl

theorem unmarked {d : Nat} {x : Digit} {c : Configuration} (f : Fires d x c) :
    ¬table.Mark c := by
  intro e
  have l : table.slot (table.position 0 (symbol d x))=table.slot (table.position 0 flag) :=
    f.1.symm.trans e.1
  have t := (table.decode 0 (symbol d x)).2
  rw [l,(table.decode 0 flag).2] at t
  contradiction

def residual (d : Nat) (x : Digit) :=
  table.width (symbol d x)-table.addr (symbol d x)-1

theorem process (d : Nat) (x : Digit) (tail : List Token) :
    ∃ c, table.Clear (table.state 0 (symbol d x::tail)) (table.addr (symbol d x)) c ∧
      Fires d x c ∧ ∀ y,table.Clear (redirect c (address d y)) (residual d x)
        (table.state 0 (tail++table.output 0 (symbol d y))) := by
  let u := symbol d x
  let i := table.position 0 u
  let m := table.width u-table.addr u-1
  let z := List.replicate m false++table.encode tail
  refine ⟨table.raw i (true::z),?_,⟨rfl,rfl,table.rule 0 u⟩,?_⟩
  · simp only [Table.state,Table.encode,List.flatMap_cons,Table.token,List.append_assoc,
      List.cons_append]
    exact table.zeros _ _ _
  intro y
  let v := symbol d y
  rw [Anchor.turn,show address d y=table.slot (table.position 0 v) by rfl,table.rule]
  have h := table.zeros (i+1) m (table.encode tail++table.encode (table.output 0 v))
  have l : i+1+m=table.boundary 0+table.width u := by
    have := table.spacing u
    unfold i m Table.position
    omega
  rw [l] at h
  unfold Table.raw at h
  rw [table.fresh,show table.delta u=0 by rfl,Fin.zero_add] at h
  rw [show z=List.replicate m false++table.encode tail from rfl,List.append_assoc]
  change table.Clear _ m (table.state 0 (tail++table.output 0 v))
  rw [Table.state,show table.encode (tail++table.output 0 v)=
    table.encode tail++table.encode (table.output 0 v) by simp [Table.encode]]
  exact h

theorem straight (d : Nat) (x : Digit) (tail : List Token) :
    table.Clear (table.state 0 (symbol d x::tail)) (table.encode [symbol d x]).length
      (table.state 0 (tail++table.output 0 (symbol d x))) := by
  obtain ⟨c,a,f,h⟩ := process d x tail
  have l := h x
  rw [same f] at l
  have t : (table.encode [symbol d x]).length=table.addr (symbol d x)+(residual d x+1) := by
    simp [Table.encode,Table.token,residual]
  rw [t]
  exact a.add (.more (unmarked f) l)

def Within (c y : Configuration) (lim : Nat) :=
  ∃ i j z,j≤lim ∧ table.Clear c i z ∧ table.Clear y j z

theorem aligned {L R d i : Nat} {x y : Line} (h : i<Anchor.width L R d)
    (u : ∀ j,j≠i → x j=y j) :
    ∃ c, table.Clear (table.state 0 (Anchor.frame L R d x)) (relative (Anchor.exponent L R d) d i (x i)) c ∧
      Fires d (x i) c ∧ Within (redirect c (address d (y i))) (table.state 0 (Anchor.frame L R d y))
        (table.encode (Anchor.frame L R d y)).length := by
  obtain ⟨z,p⟩ := Anchor.counted (Anchor.exponent L R d) d i x (by unfold Anchor.exponent;omega)
  obtain ⟨e,r⟩ := Anchor.common u L R d
  rw [frameSplit x h,frameSplit y h,←e,←r]
  have a := p (symbol d (x i)::Anchor.rest L R d i x)
  have b := p (symbol d (y i)::Anchor.rest L R d i x)
  rw [List.cons_append] at a b
  obtain ⟨c,q,f,g⟩ := process d (x i) (Anchor.rest L R d i x++z)
  have v := b.add (straight d (y i) (Anchor.rest L R d i x++z))
  refine ⟨c,?_,f,_,_,_,?_,g (y i),v⟩
  · rw [relative,←ScanHead.measured _ _ _ x]
    exact a.add q
  simp [Table.encode]

end Rule30.Watched.Control.Seven.Edge.Rotor
