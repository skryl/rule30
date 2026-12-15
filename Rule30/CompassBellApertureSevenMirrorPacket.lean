import Rule30.CompassBellApertureSevenMirrorExact

namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan Token Tag ScanHead

variable {L R d i : Nat} {x y : Line}

def rest (L R d i : Nat) (x : Line) :=
  cells (width L R d-(i+1)) (fun j => symbol d (x (i+1+j))) ++ [ec (Edge.phase d)]

theorem frameSplit (s : Line) (h : i<width L R d) :
    frame L R d s=preamble (exponent L R d) d i s++symbol d (s i)::rest L R d i s := by
  let l := cells (Scan.period (exponent L R d)) (fun j => kc (stage 0 j)) ++ [sc]
  change l++cells (width L R d) (fun j => symbol d (s j))++[ec (Edge.phase d)]=_
  have z := splitCells (i+1) (width L R d-(i+1)) (fun j => symbol d (s j))
  rw [Nat.add_sub_of_le h,longer] at z
  rw [z]
  simp [preamble,l,rest]

theorem common (u : ∀ j,j≠i → x j=y j) (L R d : Nat) :
    preamble (exponent L R d) d i x=preamble (exponent L R d) d i y ∧
    rest L R d i x=rest L R d i y := by
  constructor
  · have h : cells i (fun j => symbol d (x j))=cells i (fun j => symbol d (y j)) := by
      unfold cells
      apply Scan.congr
      intro j l;simp only [u j (by omega)]
    rw [preamble,preamble,h]
  have h : cells (width L R d-(i+1)) (fun j => symbol d (x (i+1+j)))=
      cells (width L R d-(i+1)) (fun j => symbol d (y (i+1+j))) := by
    unfold cells
    apply Scan.congr
    intro j _;simp only [u (i+1+j) (by omega)]
  rw [rest,rest,h]

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem oneDigit (h : i<width L R d) (u : ∀ j,j≠i → x j=y j) :
    ∃ c, table.Clear (table.state 0 (frame L R d x)) (relative (exponent L R d) d i (x i)) c ∧
      Fires d (x i) c ∧ Matches (redirect c (address d (y i))) (table.state 0 (frame L R d y)) := by
  obtain ⟨z,p⟩ := counted (exponent L R d) d i x (by unfold exponent;omega)
  obtain ⟨e,r⟩ := common u L R d
  rw [frameSplit x h,frameSplit y h,←e,←r]
  have a := p (symbol d (x i)::rest L R d i x)
  have b := p (symbol d (y i)::rest L R d i x)
  rw [List.cons_append] at a b
  obtain ⟨c,q,f,g⟩ := substitute d (x i) (y i) (rest L R d i x++z)
  refine ⟨c,?_,f,g.before b⟩
  rw [relative,←measured _ _ _ x]
  exact a.add q

end Rule30.Watched.Control.Seven.Edge.Anchor
