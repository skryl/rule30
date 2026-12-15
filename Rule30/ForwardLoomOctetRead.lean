import Rule30.ForwardLoomOctetWords

/-! A local reader has no counter and no access to past rows.
Cell zero is the newest pin. The other 49 cells identify the seven
older admissions. The three most recent among them have raw taps. -/
namespace Rule30.ForwardLoom.Octet
open Packet (Has evolve)
open Plan.Packed (pack pack_bit)

def Block (x : Row) (r : Index) (b : Bool) := Has x 0 50 (packet r b)
def select (x : Row) := pack (fun j => x (↑j+1)) 49
def older (x : Row) (k : Nat) :=
  (List.ofFn fun r : Index => (select x==high r && (history r).testBit k)).any id
def age (x : Row) : Nat → Bool
  | 0 => x 0
  | k+1 => older x k
def set (x : Row) (v : Bool) : Row := fun j => if j=0 then v else x j

variable {x : Row} {r s : Index} {b v : Bool}

theorem sorted (r s : Index) (h : r.val<s.val) : high r<high s := by
  obtain ⟨a,ha⟩ := s
  change r.val<a at h
  induction a with
  | zero => omega
  | succ a ih =>
    have e := increasing ⟨a,by omega⟩
    change high ⟨a,by omega⟩<high ⟨a+1,ha⟩ at e
    have d : r.val≤a := by omega
    rcases Nat.eq_or_lt_of_le d with d|d
    · rwa [show r=(⟨a,by omega⟩ : Index) from Fin.ext d]
    exact Nat.lt_trans (ih (by omega) d) e

theorem unique (h : high r=high s) : r=s := by
  rcases Nat.lt_trichotomy r.val s.val with a|a|a
  · have := sorted _ _ a;omega
  · exact Fin.ext a
  have := sorted _ _ a;omega

theorem tail (r : Index) (b : Bool) (k : Nat) :
    (packet r b).testBit (k+1)=(high r).testBit k := by
  cases b <;> simp [packet,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.toNat,Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem Block.selected (h : Block x r b) : select x=high r := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [select,pack_bit]
  by_cases d : k<49
  · rw [decide_eq_true d,Bool.true_and,←tail r b k,h (k+1) (by omega)]
    simp
  rw [decide_eq_false d,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small r)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem Block.live (h : Block x r b) : x 0=b :=
  (h 0 (by decide)).symm.trans (direct r b).1

theorem Block.read (h : Block x r b) (k : Nat) :
    age x (k+1)=(history r).testBit k := by
  rw [age,older]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_ofFn,id_eq,Bool.and_eq_true,beq_iff_eq]
  simp only [exists_eq_right,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨s,e,g⟩
    rw [h.selected] at e
    rwa [unique e]
  exact fun a => ⟨r,h.selected,a⟩

theorem Block.raw (h : Block x r b) :
    age x 0=x 0 ∧ age x 1=x 2 ∧ age x 2=x 14 ∧ age x 3=(!x 19) := by
  obtain ⟨_,u,v,w⟩ := direct r b
  rw [h.read 0,h.read 1,h.read 2,←u,←v,←Bool.not_not ((history r).testBit 2),←w,
    h 2 (by decide),h 14 (by decide),h 19 (by decide)]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Block.change (h : Block x r b) (v : Bool) : Block (set x v) r v := by
  intro j l
  cases j with
  | zero => exact (direct _ _).1
  | succ j =>
    rw [set,if_neg (by omega),tail,←tail r b j]
    exact h _ l

theorem shifted : ∀r : Index, ∀b : Bool,
    (history (advance r b)).testBit 0=b ∧ ∀k : Fin 6,
      (history (advance r b)).testBit (k.val+1)=(history r).testBit k.val := by
  decide +kernel

theorem echoes : ∀r : Index, ∀b : Bool,
    (evolve (packet r b) 4).testBit 12=(history r).testBit 1 ∧
    (evolve (packet r b) 3).testBit 19=(history r).testBit 2 := by
  decide +kernel

theorem Block.delay (h : Block x r b) :
    run x 4 16=age x 2 ∧ run x 3 22=age x 3 := by
  rw [h.read 1,h.read 2,←(echoes r b).1,←(echoes r b).2]
  exact ⟨(Packet.Has.after h (m:=13) 4 (by decide) 12 (by decide)).symm,
    (Packet.Has.after h (m:=20) 3 (by decide) 19 (by decide)).symm⟩

end Rule30.ForwardLoom.Octet
