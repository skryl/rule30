import Rule30.CompassBellApertureSevenAnchorSignal
import Rule30.CompassBellApertureSevenCircuitPhases

namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan Token Tag ScanHead

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def Fires (d : Nat) (x : Digit) (c : CTS.Config table.program) :=
  c.phase=address d x ∧ c.tape.head?=some true ∧
  table.program.rules c.phase=table.encode [dd (Edge.phase d) x x]

theorem packet {L R d i : Nat} (s : Line) (h : i<width L R d) :
    ∃ z,frame L R d s=preamble (exponent L R d) d i s++symbol d (s i)::z := by
  let rest := cells (width L R d-(i+1)) (fun j => symbol d (s (i+1+j))) ++ [ec (Edge.phase d)]
  refine ⟨rest,?_⟩
  let l := cells (Scan.period (exponent L R d)) (fun j => kc (stage 0 j)) ++ [sc]
  change l++cells (width L R d) (fun j => symbol d (s j))++[ec (Edge.phase d)]=_
  have z := splitCells (i+1) (width L R d-(i+1)) (fun j => symbol d (s j))
  rw [Nat.add_sub_of_le h,longer] at z
  rw [z]
  simp [preamble,l,rest]

theorem pulse {L R d i : Nat} (s : Line) (h : i<width L R d) :
    ∃ l r : Bits,table.encode (frame L R d s)=l++true::r ∧
      l.length=relative (exponent L R d) d i (s i) := by
  obtain ⟨z,g⟩ := packet s h
  let a := symbol d (s i)
  refine ⟨table.encode (preamble (exponent L R d) d i s)++List.replicate (table.addr a) false,
    List.replicate (table.width a-table.addr a-1) false++table.encode z,?_,?_⟩
  · rw [g,Tag.Table.encode,List.flatMap_append]
    simp [Table.encode,Table.token,a]
  rw [List.length_append,List.length_replicate]
  change (Edge.reader.encode _).length+_= _
  rw [measured]
  rfl

theorem consume (l r : Bits) (p : Nat) :
    ∃ z,iterateSource CTS.next (table.raw p (l++r)) l.length=table.raw (p+l.length) (r++z) := by
  induction l generalizing p r with
  | nil => exact ⟨[],by simp; rfl⟩
  | cons b l ih =>
    rw [List.cons_append,List.length_cons,iterateSource,table.one]
    cases b
    · rw [if_neg (by decide),show p+(l.length+1)=p+1+l.length by omega]
      exact ih r _
    rw [if_pos rfl,List.append_assoc]
    obtain ⟨z,h⟩ := ih (r++table.program.rules (table.slot p)) (p+1)
    exact ⟨table.program.rules (table.slot p)++z,by
      rw [h,List.append_assoc,show p+(l.length+1)=p+1+l.length by omega]⟩

theorem activeAt {L R d i : Nat} (s : Line) (h : i<width L R d) :
    let j := relative (exponent L R d) d i (s i)
    j<(table.encode (frame L R d s)).length ∧
    Fires d (s i) (iterateSource CTS.next (table.state 0 (frame L R d s)) j) := by
  obtain ⟨l,r,p,q⟩ := pulse s h
  dsimp only
  rw [←q,Table.state,p]
  refine ⟨by simp,?_⟩
  obtain ⟨z,g⟩ := consume l (true::r) 0
  rw [show table.boundary 0=0 by rfl,g,Nat.zero_add,q]
  have e := ScanHead.aligned (exponent L R d) d i (s i) (by unfold exponent;omega)
  rw [Fires,Table.raw]
  dsimp only
  change Edge.reader.slot _=address d (s i) ∧ _
  exact ⟨e,rfl,by rw [show table.slot _=address d (s i) from e];exact table.rule 0 (symbol d (s i))⟩

end Rule30.Watched.Control.Seven.Edge.Anchor
