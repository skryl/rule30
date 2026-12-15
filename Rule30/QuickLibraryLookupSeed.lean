import Rule30.QuickLibraryLookupScan

/-!
The table is stored in ascending physical order, one raw operand
per 96 sites. Its negative indices are zero in the periodic western
tail. The proof keeps any desired finite number of those cells.
-/
namespace Rule30.Quick.Seven.Library.Braid.Lookup
open Packet Pace
set_option exponentiation.threshold 300

def low (n : Nat) : Int := 25-96*↑(capacity n)

def extend (p : Table) (i : Int) := if i<0 then false else p i.toNat

def shifted (p : Table) (k i : Nat) := extend p (↑i-↑k)

def row (a : Bool) (s : List Record) (p : Table) : Row := fun i =>
  let j := origin s.length
  if j≤i then if i<j+32 then (launch a).testBit (i-j).toNat else false
  else if 25≤i then paint j (script s) i
  else
    let z := i-low s.length
    (Tile.cell (extend p (z/96))).init.testBit (z%96).toNat

variable {x : Row} {j : Int} {n : Nat} {p : Table}

theorem collect (h : ∀ r<n, Has x (j-96*↑n+96*↑r) 96 (Tile.cell (p r)).init) :
    Bed x j 0 (cells p n) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    rw [cells,Bed,Tile.init_eq,show (↑(Tile.cell (p n)).width:Int)=96 by rfl]
    constructor
    · have u := h n (by omega)
      rw [show j-96*↑(n+1:Nat)+96*↑n=j-96 by omega] at u
      exact u
    apply ih
    intro r hr
    rw [show j-96-96*↑n+96*↑r=j-96*↑(n+1:Nat)+96*↑r by omega]
    exact h _ (by omega)

theorem placed (a : Bool) (s : List Record) (p : Table) (i : Int)
    (hi : i<↑(capacity s.length)) :
    Has (row a s p) (low s.length+96*i) 96 (Tile.cell (extend p i)).init := by
  intro k hk
  have bound : low s.length+96*i+↑k<25 := by unfold low;omega
  simp only [row]
  rw [if_neg (by unfold origin;omega),if_neg (by omega),
    show (low s.length+96*i+↑k-low s.length)/96=i by omega,
    show ((low s.length+96*i+↑k-low s.length)%96).toNat=k by omega]

theorem table (a : Bool) (s : List Record) (p : Table) (k : Nat) :
    Bed (row a s p) 25 0 (cells (shifted p k) (capacity s.length+k)) := by
  apply collect
  intro r hr
  rw [shifted,show (25:Int)-96*↑(capacity s.length+k:Nat)+96*↑r=
    low s.length+96*(↑r-↑k) by unfold low;omega]
  exact placed a s p _ (by omega)

theorem loaded (a : Bool) (s : List Record) (p : Table) :
    Query (row a s p) a s p := by
  constructor
  · intro i hi
    simp only [row]
    rw [if_pos (by omega),if_pos (by omega),
      show (origin s.length+↑i-origin s.length).toNat=i by omega]
  · apply painted
    intro i lo hi
    rw [script_width] at lo
    simp only [row]
    rw [if_neg (by omega),if_pos (by unfold origin at lo;omega)]
  have t := table a s p 0
  rw [show shifted p 0=p by funext i;simp [shifted,extend],Nat.add_zero] at t
  exact t

theorem literal (a : Bool) (s : List Record) (p : Table) (r : Nat) (le : r≤s.length) :
    row a s p (low s.length+96*↑r+85)=p r := by
  have u := placed a s p (↑r) (by unfold capacity;omega) 85 (by decide)
  rw [cell_literal,if_pos rfl] at u
  simpa [extend] using u.symm

theorem raw_record {d : Record} {u v : List Record} (h : Bed x j 0 (script (u++d::v))) :
    Has x (j-670*↑u.length-274) 274 (initial d) := by
  induction u generalizing j with
  | nil =>
    rw [List.nil_append,script] at h
    rw [show j-670*↑([] : List Record).length-274=j-274 by simp,←first d]
    exact h.head
  | cons a u ih =>
    rw [List.cons_append,script] at h
    have m : Bed x (j-274-198-198) 0 (script (u++d::v)) := h.tail.tail.tail
    rw [List.length_cons,show j-670*↑(u.length+1:Nat)-274=
      j-274-198-198-670*↑u.length-274 by omega]
    exact ih m

theorem blank (a : Bool) (s : List Record) (p : Table) :
    Closed (row a s p) (origin s.length) := by
  intro i hi
  simp only [row]
  rw [if_pos (by omega),if_neg (by omega)]

end Rule30.Quick.Seven.Library.Braid.Lookup
