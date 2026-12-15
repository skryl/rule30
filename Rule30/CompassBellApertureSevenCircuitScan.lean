import Rule30.CompassBellApertureSevenCircuitGates

/-!
A displayed data cell of the periodic source is an actual active
instruction of its fixed binary cyclic tag table. At that boundary
the head bit is one and the current phase selects the specified data
appendant. No earlier mark intervenes.
-/
namespace Rule30.Watched.Control.Seven.Edge.ScanHead
open Scan Scan.Token Tag

def symbol (d : Nat) (x : Digit) := dc (Edge.phase d) x x
def address (d : Nat) (x : Digit) := reader.slot (reader.position 0 (symbol d x))

def Active (d : Nat) (x : Digit) (c : CTS.Config reader.program) :=
  c.phase=address d x ∧ c.tape.head?=some true ∧
  reader.program.rules c.phase=reader.encode [dd (Edge.phase d) x x]

theorem distinct (d : Nat) {x y : Digit} (h : address d x=address d y) : x=y := by
  have e := (reader.decode 0 (symbol d x)).2
  rw [show reader.slot (reader.position 0 (symbol d x))=address d y from h,
    address,(reader.decode _ _).2] at e
  rw [symbol,symbol] at e
  exact (Token.dc.inj e).2.1.symm

theorem firstPhase (k : Nat) (u : 0<k) : Scan.phase (accum (stage 0) (Scan.period k))=0 := by
  have v : 2<Scan.period k := by
    cases k with
    | zero => omega
    | succ k => rw [Scan.twice];have := Scan.positive k;omega
  have e : accum (stage 0) (Scan.period k)=stage (0+1) (Scan.period k-1) := by
    rw [show ∀ m,0<m → accum (stage 0) m=P (stage 0) (m-1) by
      rintro (_|j) a;omega;rfl]
    · rfl
    omega
  rw [e,Scan.last _ _ (by omega),if_neg (by omega)]
  rfl

theorem land (d : Nat) (x : Digit) (tail : List Token) :
    ∃ c,reader.Clear (reader.state 0 (symbol d x::tail)) (reader.addr (symbol d x)) c ∧
      Active d x c := by
  let a := symbol d x
  let v := List.replicate (reader.width a-reader.addr a-1) false++reader.encode tail
  refine ⟨reader.raw (reader.position 0 a) (true::v),?_,rfl,rfl,?_⟩
  · simp only [Table.state,Table.encode,List.flatMap_cons,Table.token,List.append_assoc,
      List.cons_append]
    exact reader.zeros _ _ _
  exact reader.rule 0 a

theorem visit {w : List Bool} {d : Nat} {s : Line} (i : Nat) (h : i<extent w d) :
    ∃ j c,reader.Clear (reader.state 0 (frame w d s)) j c ∧ Active d (s i) c := by
  let k := scale w d
  let n := Scan.period k
  let pre := cells n (fun j => kc (stage 0 j)) ++ [sc]
  have p := collect model n (stage 0)
  rw [show Scan.phase (accum (stage 0) n)=0 from firstPhase k (by unfold k scale;omega)] at p
  have a := p.append (Scan.hold model 0 sc (by simp) rfl)
  have b := Scan.copy model i 0 (fun j => symbol d (s j)) (fun j => dd (Edge.phase d) (s j) (s j))
    (fun j => Scan.hold model 0 _ (by simp [symbol]) rfl)
  have f := a.append b
  let suffix := cells (extent w d-(i+1)) (fun j => symbol d (s (i+1+j))) ++ [ec (Edge.phase d)]
  have e : frame w d s=(pre++cells i (fun j => symbol d (s j)))++symbol d (s i)::suffix := by
    change pre++cells (extent w d) (fun j => symbol d (s j))++[ec (Edge.phase d)]=_
    have z := splitCells (i+1) (extent w d-(i+1)) (fun j => symbol d (s j))
    rw [Nat.add_sub_of_le h,longer] at z
    rw [z]
    simp [suffix]
  obtain ⟨j,_,g⟩ := f (symbol d (s i)::suffix)
  rw [List.cons_append] at g
  rw [e]
  obtain ⟨c,l,v⟩ := land d (s i) (suffix ++ _)
  exact ⟨_,c,g.add l,v⟩

end Rule30.Watched.Control.Seven.Edge.ScanHead
