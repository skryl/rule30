import Rule30.TwoRayField

/-!
Read a stored table, label, both unary lanes and the physical test from
a general calibrated board. The reader needs no absolute marker phase.
-/
namespace Rule30.Two.Ray.Field
open Arithmetic Ruler
open Stored (room place)
open Transit.Post (ray)
variable {m : Nat}

def Board.memory (s : Board) : Tape := fun i => s.read (7+i)
def Board.labels (s : Board) := Fast.scan s.memory 0 s.width
def Board.pc (s : Board) (m : Nat) : Label m :=
  ROM.takeLabel (fun i => s.read (place m (i+7))) m
def Board.bead (s : Board) (m : Nat) (x : Bool) (i : Nat) :=
  s.read (place m (index m x i))

def Board.lane (s : Board) (m : Nat) (x : Bool) : Tape
  | 0 => s.bead m x 0
  | i+1 => s.lane m x i && s.bead m x (i+1)

def Board.next (s : Board) (p : Table m) :=
  branch (s.pc m) (p (s.pc m)) (answer s.row)
def Board.out (s : Board) (p : Table m) (x : Bool) := feed (p (s.pc m)) x (s.lane m x)

structure Ready (s : Board) (p : Table m) (c : State m) : Prop extends Calibrated s where
  record : Agree (room c) s.read (Stored.insert p (code p c))

variable {s : Board} {p : Table m} {c : State m}

theorem Calibrated.low (h : Calibrated s) (a : Nat) (e : ∀ j≥5, s.row j=bank a j)
    (i : Nat) (l : i≤5) : s.read i=raw (bank a) i := by
  have b : 5≤ray i := by
    have c := positions.2.2
    rcases Nat.eq_or_lt_of_le l with d|d
    · rw [d,c]; exact Int.le_refl _
    have := Transit.Post.rays.earlier d
    omega
  rw [Board.read,h.agreement a i (fun j q => e _ (by omega))]
  exact e _ b

theorem Calibrated.bound (h : Calibrated s) {i : Nat} (a : s.read i=true) : i≤s.width := by
  have e := h.rays.upper i
  have d : s.tap 0≤14 := by rw [Board.tap];omega
  obtain ⟨l,u,v⟩ := h.endAt
  apply Classical.byContradiction
  intro n
  exact Bool.noConfusion (a.symm.trans (v.2 _ (by omega)))

theorem Ready.read (h : Ready s p c) (i : Nat) (b : i<size c) :
    s.read (place m i)=code p c i := by
  rw [h.record _ (by unfold room place;split <;> omega),Stored.insert,place]
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]

theorem Ready.rom (h : Ready s p c) : Agree (ROM.length m) s.memory (ROM.bits p) := by
  intro i b
  rw [Board.memory,h.record _ (by unfold room size;omega),Stored.insert,
    if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

theorem Ready.labels (h : Ready s p c) : s.labels=m := by
  have high : s.read (7+m)=true := by
    change s.memory m=true
    rw [h.rom _ (by unfold ROM.length;omega),ROM.bits,if_pos (by omega)]
    simp
  rw [Board.labels,Fast.scan_eq]
  exact ROM.header h.rom (by have := h.bound high;omega)

theorem Ready.pc (h : Ready s p c) : s.pc m=c.pc := by
  apply ROM.take_eq
  intro i b
  rw [h.read _ (by unfold size;omega),code,pack,if_pos (by omega)]

theorem Ready.bead (h : Ready s p c) (x : Bool) {i : Nat} (a : i≤count c x) :
    s.bead m x i=unary (count c x) i := by
  rw [Board.bead,h.read _ (before c x a),code,select_bit]
  cases x <;> rfl

theorem Ready.lane (h : Ready s p c) (x : Bool) : s.lane m x=unary (count c x) := by
  funext i
  induction i with
  | zero => exact h.bead x (Nat.zero_le _)
  | succ i ih =>
    rw [Board.lane,ih]
    by_cases l : i<count c x
    · rw [h.bead _ l,unary,decide_eq_true l,Bool.true_and]
    rw [unary,unary,decide_eq_false l,Bool.false_and,decide_eq_false (by omega)]

theorem Ready.gate (h : Ready s p c) :
    Gate s.row (unary c.x 0) (unary c.y 0) (selects (p c.pc)) := by
  obtain ⟨a,e⟩ := h.head
  have f (i : Nat) (l : i≤5) : bank a (ray i)=code p c i := by
    change raw (bank a) i=_
    rw [← h.low a e i l]
    have v := h.read i (by unfold size;omega)
    rwa [place,if_pos (by omega)] at v
  have g := Ray.gate a (f 0 (by decide)) (f 2 (by decide)) (f 5 (by decide))
  rw [f 1 (by decide),f 4 (by decide),f 3 (by decide)] at g
  intro j b
  rw [e 6 (by decide),e (5+j) (by omega)]
  exact g j b

theorem Ready.halt (h : Ready s p c) : s.read 6=true ↔ stopped p c := by
  have a : s.read 6=done (p c.pc) := h.read 6 (by unfold size;omega)
  rw [a,stopped]
  cases p c.pc <;> simp [done]

theorem Ready.next (h : Ready s p c) : s.next p=(step p c).pc := by
  have f : answer s.row=decide (count c (selects (p c.pc))=0) := by
    rw [h.gate.output]
    have a (n : Nat) : (!unary n 0)=decide (n=0) := by cases n <;> simp [unary]
    cases selects (p c.pc)
    · exact a c.y
    exact a c.x
  rw [Board.next,h.pc,f,step]
  cases p c.pc <;> simp only [selects,branch,count,Bool.false_eq_true,
    if_false,if_true,decide_eq_true_eq]
  all_goals split <;> rfl

theorem Ready.out (h : Ready s p c) (x : Bool) : s.out p x=unary (count (step p c) x) := by
  rw [Board.out,h.pc,h.lane,step]
  cases p c.pc <;> cases x <;> simp only [feed,count,Bool.false_eq_true,if_false,if_true,
    push_unary,pop_unary]
  all_goals split <;> simp_all only [Nat.zero_sub]

end Rule30.Two.Ray.Field
