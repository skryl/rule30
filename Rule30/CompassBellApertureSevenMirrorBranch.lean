import Rule30.CompassBellApertureSevenMirrorRun

/-!
At an active data instruction, keep the head consumption and the
phase advance. Substitute another appendant from the same table
once. After the rest of this token the orbit rejoins the scan of
the frame with the corresponding one-digit change.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan Token Tag ScanHead

abbrev Configuration := CTS.Config table.program

def redirect (c : Configuration) (p : Fin table.program.size) : Configuration :=
  ⟨(CTS.next c).phase,c.tape.tail++table.program.rules p⟩

def Matches (a b : Configuration) :=
  ∃ i j z, table.Clear a i z ∧ table.Clear b j z

def reports (c : Configuration) := Halts CTS.next table.Mark c

variable {a b c : Configuration}

theorem Matches.iff (h : Matches a b) : reports a ↔ reports b := by
  obtain ⟨i,j,z,x,y⟩ := h
  constructor
  · rintro ⟨n,m⟩
    exact y.push ⟨_,(x.shrink m).2⟩
  rintro ⟨n,m⟩
  exact x.push ⟨_,(y.shrink m).2⟩

theorem Matches.before (h : Matches a b) {k : Nat} (p : table.Clear c k b) : Matches a c := by
  obtain ⟨i,j,z,x,y⟩ := h
  exact ⟨_,_,_,x,p.add y⟩

theorem turn (i : Nat) (v : Bits) (p : Fin table.program.size) :
    redirect (table.raw i (true::v)) p=table.raw (i+1) (v++table.program.rules p) := by
  rw [redirect,table.one];rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem substitute (d : Nat) (x y : Digit) (tail : List Token) :
    ∃ c, table.Clear (table.state 0 (symbol d x::tail)) (table.addr (symbol d x)) c ∧
      Fires d x c ∧ Matches (redirect c (address d y)) (table.state 0 (symbol d y::tail)) := by
  let u := symbol d x
  let v := symbol d y
  let i := table.position 0 u
  let m := table.width u-table.addr u-1
  let z := List.replicate m false++table.encode tail
  refine ⟨table.raw i (true::z),?_,⟨rfl,rfl,table.rule 0 u⟩,?_⟩
  · simp only [Table.state,Table.encode,List.flatMap_cons,Table.token,List.append_assoc,
      List.cons_append]
    exact table.zeros _ _ _
  obtain ⟨k,_,q⟩ := Scan.hold scheme 0 v (by simp [v,symbol]) rfl tail
  refine ⟨m,k,_,?_,q⟩
  rw [turn,show address d y=table.slot (table.position 0 v) by rfl,table.rule]
  have h := table.zeros (i+1) m (table.encode tail++table.encode (table.output 0 v))
  have l : i+1+m=table.boundary 0+table.width u := by
    have := table.spacing u
    unfold i m Table.position
    omega
  rw [l] at h
  unfold Table.raw at h
  rw [table.fresh,show table.delta u=0 by rfl,Fin.zero_add] at h
  rw [show z=List.replicate m false++table.encode tail from rfl,List.append_assoc]
  change table.Clear _ _ (table.state 0 (tail++table.output 0 v))
  rw [Table.state,show table.encode (tail++table.output 0 v)=
    table.encode tail++table.encode (table.output 0 v) by simp [Table.encode]]
  exact h

end Rule30.Watched.Control.Seven.Edge.Anchor
