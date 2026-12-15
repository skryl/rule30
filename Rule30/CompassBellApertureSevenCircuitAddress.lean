import Rule30.CompassBellApertureSevenCircuitLatency

/-!
Within the first clock scan of a frame, each active binary data
instruction has an exact offset. Its active phase lies in the same
fixed table for all frame sizes.
-/
namespace Rule30.Watched.Control.Seven.Edge.ScanHead
open Scan Token Tag
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000

def preamble (k d i : Nat) (s : Line) :=
  cells (Scan.period k) (fun j => kc (stage 0 j)) ++ [sc] ++
  cells i (fun j => symbol d (s j))

def relative (k d i : Nat) (x : Digit) :=
  8460*2^k+3384*(i+1)+reader.addr (symbol d x)

theorem tokenLength (a : Token) :
    (reader.token a).length=reader.width a := by
  have h := reader.spacing a
  rw [Table.token,List.length_append,List.length_replicate,List.length_cons,List.length_replicate]
  omega

theorem appendCode (l r : Tape) : reader.encode (l++r)=reader.encode l++reader.encode r :=
  List.flatMap_append

theorem periodBits (n : Nat) :
    (reader.encode (cells (2*n) (fun i => kc (stage 0 i)))).length=8460*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,longer,longer,appendCode,appendCode,
      List.length_append,List.length_append,ih]
    have a : stage 0 (2*n)=2 := by change Scan.clock _=_;rw [Scan.alternates,if_pos (by omega)]
    have b : stage 0 (2*n+1)=0 := by change Scan.clock _=_;rw [Scan.alternates,if_neg (by omega)]
    rw [a,b,show (reader.encode [kc 2]).length=5076 by decide +kernel,
      show (reader.encode [kc 0]).length=3384 by decide +kernel]
    omega

theorem measured (k d i : Nat) (s : Line) :
    (reader.encode (preamble k d i s)).length=8460*2^k+3384*(i+1) := by
  have a : (reader.encode (cells i (fun j => symbol d (s j)))).length=3384*i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [longer,appendCode,List.length_append,ih,show (reader.encode [symbol d (s i)]).length=3384 by
        rw [show reader.encode [symbol d (s i)]=reader.token (symbol d (s i)) by simp [Table.encode],
          tokenLength]
        rfl]
      omega
  rw [preamble,appendCode,appendCode,List.length_append,List.length_append,a,Scan.period,periodBits,
    show (reader.encode [sc]).length=3384 by decide +kernel]
  omega

theorem packet {w : List Bool} {d i : Nat} (s : Line) (h : i<extent w d) :
    ∃ z,frame w d s=preamble (scale w d) d i s++symbol d (s i)::z := by
  let rest := cells (extent w d-(i+1)) (fun j => symbol d (s (i+1+j))) ++ [ec (Edge.phase d)]
  refine ⟨rest,?_⟩
  let l := cells (Scan.period (scale w d)) (fun j => kc (stage 0 j)) ++ [sc]
  change l++cells (extent w d) (fun j => symbol d (s j))++[ec (Edge.phase d)]=_
  have z := splitCells (i+1) (extent w d-(i+1)) (fun j => symbol d (s j))
  rw [Nat.add_sub_of_le h,longer] at z
  rw [z]
  simp [preamble,l,rest]

theorem pulse {w : List Bool} {d i : Nat} (s : Line) (h : i<extent w d) :
    ∃ l r : Bits,reader.encode (frame w d s)=l++true::r ∧
      l.length=relative (scale w d) d i (s i) := by
  obtain ⟨z,g⟩ := packet s h
  let a := symbol d (s i)
  refine ⟨reader.encode (preamble (scale w d) d i s)++List.replicate (reader.addr a) false,
    List.replicate (reader.width a-reader.addr a-1) false++reader.encode z,?_,?_⟩
  · rw [g,appendCode]
    simp [Table.encode,Table.token,a]
  rw [List.length_append,List.length_replicate,measured]
  rfl

theorem aligned (k d i : Nat) (x : Digit) (u : 0<k) :
    reader.slot (relative k d i x)=address d x := by
  cases k with
  | zero => omega
  | succ k =>
    apply Fin.ext
    change (8460*2^(k+1)+3384*(i+1)+reader.addr (symbol d x))%3384=
      (0+reader.addr (symbol d x))%3384
    rw [Nat.pow_succ]
    omega

theorem consume (l r : Bits) (p : Nat) :
    ∃ z,iterateSource CTS.next (reader.raw p (l++r)) l.length=reader.raw (p+l.length) (r++z) := by
  induction l generalizing p r with
  | nil => exact ⟨[],by simp; rfl⟩
  | cons b l ih =>
    rw [List.cons_append,List.length_cons,iterateSource,reader.one]
    cases b
    · rw [if_neg (by decide),show p+(l.length+1)=p+1+l.length by omega]
      exact ih r _
    rw [if_pos rfl,List.append_assoc]
    obtain ⟨z,h⟩ := ih (r++reader.program.rules (reader.slot p)) (p+1)
    exact ⟨reader.program.rules (reader.slot p)++z,by
      rw [h,List.append_assoc,show p+(l.length+1)=p+1+l.length by omega]⟩

theorem activeAt {w : List Bool} {d i : Nat} (s : Line) (h : i<extent w d) :
    let j := relative (scale w d) d i (s i)
    j<(reader.encode (frame w d s)).length ∧
    Active d (s i) (iterateSource CTS.next (reader.state 0 (frame w d s)) j) := by
  obtain ⟨l,r,p,q⟩ := pulse s h
  dsimp only
  rw [←q,Table.state,p]
  refine ⟨by simp,?_⟩
  obtain ⟨z,g⟩ := consume l (true::r) 0
  rw [show reader.boundary 0=0 by rfl,g,Nat.zero_add,q]
  have e := aligned (scale w d) d i (s i) (by unfold scale;omega)
  rw [Active,Table.raw]
  dsimp only
  rw [e]
  exact ⟨rfl,rfl,reader.rule 0 (symbol d (s i))⟩

end Rule30.Watched.Control.Seven.Edge.ScanHead
