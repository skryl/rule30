import Rule30.PortRemoteFlight
import Rule30.PortRemoteRelayEdit
import Rule30.PortRemoteStation
import Rule30.PortWriteGateLeft

/-!
An instance of the existing PORT_WRITE computer. Two near input
cells write a NAND. The write chooses one of two distant raw data
cells, and a finite receiver at site 21 latches the answer.
-/
namespace Rule30.PortWrite.Remote

/-- The first tail bit is site 10. The packet starts at site 2n+13. -/
def payload (n : Nat) (c d : Bool) (v : Bits) : Bits := fun i =>
  if i<2*n+3 then decide (i=0)
  else if i<2*n+49 then (records c d).testBit (i-(2*n+3))
  else v (i-(2*n+49))

def memory (n : Nat) (a b c d : Bool) (v : Bits) :=
  Gate.input a false b (payload n c d v)

def raw (n : Nat) (a b c d : Bool) (v : Bits) :=
  Gate.row (memory n a b c d v)

def installed (n : Nat) (a b c d : Bool) (v : Bits) :=
  shift (raw n a b c d v) n

theorem ready (n : Nat) (a b c d : Bool) (v : Bits) :
    Gate.Ready (memory n a b c d v) := (Gate.entry a false b _).1

private theorem program_bits (a b : Bool) (i : Fin 17) :
    (source a b).testBit i.val=Gate.code (16-i.val) := by
  decide +revert +kernel

private theorem operand_bits (a b : Bool) (i : Fin 9) :
    (source a b).testBit (i.val+17) =
      (0x3e+a.toNat+64*false.toNat+256*b.toNat).testBit i.val := by
  decide +revert +kernel

theorem layout (n : Nat) (a b c d : Bool) (v : Bits) :
    Layout (raw n a b c d v) n a b c d := by
  constructor
  · intro i hi
    rw [raw,Gate.row,start,load]
    by_cases left : i<17
    · rw [if_pos (by omega),show -16+(i:Int)= -↑(16-i:Nat) by omega,Gate.actual]
      exact program_bits a b ⟨i,left⟩
    rw [if_neg (by omega),memory,Gate.input]
    by_cases gate : i<26
    · rw [if_pos (by omega)]
      have e := operand_bits a b ⟨i-17,by omega⟩
      dsimp only at e
      rwa [show i-17+17=i by omega,show i-17=(-16+(i:Int)-1).toNat by omega] at e
    rw [if_neg (by omega),payload,if_pos (by omega)]
    by_cases edge : i=26
    · subst i
      cases a <;> cases b <;> decide
    rw [decide_eq_false (by omega)]
    have small : source a b < 2^27 := by cases a <;> cases b <;> decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (by omega)))
  intro i hi
  rw [raw,Gate.row,start,load,if_neg (by omega),memory,Gate.input,if_neg (by omega),
      payload,if_neg (by omega),if_pos (by omega)]
  congr 1
  omega

/-- All cells outside the four input sites are independent of the inputs. -/
theorem independent (n : Nat) (a b c d : Bool) (v : Bits) (i : Int)
    (ha : i≠1-n) (hb : i≠9-n) (hc : i≠n+15) (hd : i≠n+16) :
    installed n a b c d v i = installed n false false false false v i := by
  simp only [installed,shift,raw,Gate.row,start,load,memory,Gate.input,payload]
  split
  · rfl
  split
  · rename_i small
    have same (r t : Bool) (j : Fin 9) (l : j.val≠0) (h : j.val≠8) :
        (0x3e+r.toNat+64*false.toNat+256*t.toNat).testBit j.val =
        (0x3e+false.toNat+64*false.toNat+256*false.toNat).testBit j.val := by
      decide +revert +kernel
    exact same a b ⟨_,small⟩ (by dsimp;omega) (by dsimp;omega)
  split
  · rfl
  split
  · rename_i small
    have same (u w : Bool) (j : Fin 46) (l : j.val≠2) (h : j.val≠3) :
        (records u w).testBit j.val = (records false false).testBit j.val := by
      decide +revert +kernel
    exact same c d ⟨(i+↑n-1).toNat-9-(2*n+3),by omega⟩ (by dsimp;omega) (by dsimp;omega)
  rfl

/-- The address is a physical site at tick 14. It reappears at −1.
The only inputs to the finite receiver are successive bits at site 21. -/
theorem selector {n : Nat} (hn : Delay n) (a b c d : Bool) (v : Bits) (k : Nat) :
    let x := installed n a b c d v
    let w := run x 14 (-1-n)
    w = !(x (1-n) && x (9-n)) ∧ run x (n+14) (-1) = w ∧
    run x (n+37) 21 = (if w then x (n+15) else x (n+16)) ∧
    (∀ t<n-8, run x t 21=false) ∧ run x (n-8) 21=true ∧
    listen (signal x) (n+38+k) = .done (if w then c else d) := by
  have h := layout n a b c d v
  obtain ⟨p,q,r⟩ := h.physical hn
  obtain ⟨lo,hit⟩ := h.trigger hn
  refine ⟨p,q,r,?_,?_,?_⟩
  · intro t ht
    rw [installed,run_shift,Int.add_comm]
    exact lo t ht
  · rw [installed,run_shift,Int.add_comm]
    exact hit
  dsimp only
  rw [installed,h.receiver hn,run_shift,Int.sub_add_cancel,h.write hn]
  rfl

/-- For each setting of the records, a single write edit switches
the latched function from the first record to the second. -/
theorem intervention {n : Nat} (hn : Delay n) (c d : Bool) (v : Bits) (k : Nat) :
    let x := installed n false false c d v
    listen (signal x) (n+38+k) = .done c ∧
    listen (diagnostic x (-1-n)) (n+38+k) = .done d :=
  (layout n false false c d v).control hn k

private theorem code_add {n : Nat} (hn : 13 ∣ n) (j : Nat) (hj : 122≤j) :
    Gate.code (j+n)=Gate.code j := by
  obtain ⟨k,rfl⟩ := hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Gate.periodic _ (by omega),ih]

/-- Taking every thirteenth delay preserves even the absolute phase
of the left period. Any finite data beyond the packet are allowed. -/
theorem backgrounds {n : Nat} (hn : 13 ∣ n) (a b c d : Bool) (w : List Bool) :
    let x := installed n a b c d (blankPad w)
    (∀ i : Int, i≤ -(n:Int)-122 → x i=Gate.code (-i).toNat) ∧
    (∀ i : Int, (n:Int)+59+w.length≤i → x i=false) := by
  constructor
  · intro i hi
    rw [installed,shift,raw,Gate.row,start,load,if_pos (by omega),
        show i+n= -↑(-(i+n)).toNat by omega,Gate.actual]
    exact (code_add hn (-(i+n)).toNat (by omega)).symm.trans
      (congrArg Gate.code (by omega))
  intro i hi
  rw [installed,shift,raw,Gate.row,start,load,if_neg (by omega),memory,Gate.input,
      if_neg (by omega),payload,if_neg (by omega),if_neg (by omega),blankPad,
      List.getElem?_eq_none (by omega)]
  rfl

end Rule30.PortWrite.Remote
