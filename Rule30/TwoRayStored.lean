import Rule30.TwoRayROM

/-!
Insert an immutable copy of the complete finite program between the
seven leading cells and the one-hot PC. All six gate positions stay
unchanged. At a ready row, the header determines the program length,
the complete table, the current instruction and its physical branch.
-/
namespace Rule30.Two.Ray.Stored
open Arithmetic
open Transit.Post (ray)
variable {m : Nat}

/-- The first seven positions stay fixed. -/
def place (m i : Nat) := if i<7 then i else i+ROM.length m

def insert (p : Table m) (w : Tape) : Tape := fun j =>
  if j<7 then w j
  else if j<7+ROM.length m then ROM.bits p (j-7)
  else w (j-ROM.length m)

def room (c : State m) := size c+ROM.length m

def memory (z : Row) : Tape := fun i => raw z (7+i)

def Ready (p : Table m) (c : State m) (t : Nat) :=
  Agree (room c) (raw (bank t)) (insert p (code p c))

def pc (z : Row) (m : Nat) : Label m :=
  ROM.takeLabel (fun i => raw z (place m (i+7))) m

def choose (p : Table m) (z : Row) : Label m :=
  branch (pc z m) (p (pc z m)) (answer z)

def bead (m : Nat) (z : Row) (x : Bool) (i : Nat) :=
  raw z (place m (index m x i))

variable {p : Table m} {c : State m} {t : Nat}

theorem Ready.read (h : Ready p c t) (j : Nat) (l : j<size c) :
    raw (bank t) (place m j)=code p c j := by
  rw [h _ (by unfold place room;split <;> omega),insert,place]
  by_cases b : j<7
  · rw [if_pos b,if_pos b]
  rw [if_neg b,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]

theorem Ready.rom (h : Ready p c t) :
    Agree (ROM.length m) (memory (bank t)) (ROM.bits p) := by
  intro i l
  rw [memory,h _ (by unfold room size;omega),insert,if_neg (by omega),
    if_pos (by omega),Nat.add_sub_cancel_left]

theorem Ready.table (h : Ready p c t) : ROM.decode (memory (bank t)) m=p :=
  ROM.recover h.rom

theorem high_bound {i : Nat} (h : raw (bank t) i=true) : i<2*t := by
  have u := Transit.Post.rays.upper i
  rw [Transit.Post.base.1] at u
  by_cases a : i<2*t
  · exact a
  have d := (Transit.Post.edge.after t).2 (ray i+↑t) (by omega)
  exact False.elim (Bool.noConfusion (h.symm.trans d))

theorem Ready.header (h : Ready p c t) :
    Odometer.first (memory (bank t)) (2*t)=m := by
  have a : raw (bank t) (7+m)=true := by
    change memory (bank t) m=true
    rw [h.rom _ (by unfold ROM.length;omega),ROM.bits,if_pos (Nat.le_refl _)]
    simp
  exact ROM.header h.rom (by have := high_bound a;omega)

theorem Ready.label (h : Ready p c t) : pc (bank t) m=c.pc := by
  apply ROM.take_eq
  intro i l
  rw [h.read _ (by unfold size;omega),code,pack,if_pos (by omega)]

theorem Ready.bit (h : Ready p c t) (x : Bool) {i : Nat} (a : i≤count c x) :
    bead m (bank t) x i=unary (count c x) i := by
  rw [bead,h.read _ (before c x a),code,select_bit]
  cases x <;> rfl

theorem Ready.length (h : Ready p c t) (x : Bool) : count c x≤t+1 := by
  apply Classical.byContradiction
  intro b
  have d := high_bound (h.bit x (by omega : t+1≤count c x) |>.trans (decide_eq_true (by omega)))
  cases x <;> simp [place,index] at d <;> split at d <;> omega

theorem Ready.gate (h : Ready p c t) :
    Gate (bank t) (unary c.x 0) (unary c.y 0) (selects (p c.pc)) := by
  have f (i : Nat) (l : i<7) : bank t (ray i)=code p c i := by
    have e := h.read i (by unfold size;omega)
    rw [place,if_pos l] at e
    exact e
  have g := Ray.gate t (f 0 (by decide)) (f 2 (by decide)) (f 5 (by decide))
  rw [f 1 (by decide),f 4 (by decide),f 3 (by decide)] at g
  exact g

theorem Ready.halt (h : Ready p c t) : bank t (ray 6)=true ↔ stopped p c := by
  have a : bank t (ray 6)=done (p c.pc) := h.read 6 (by unfold size;omega)
  rw [a,stopped]
  cases p c.pc <;> simp [done]

theorem Ready.choose (h : Ready p c t) : Stored.choose p (bank t)=(step p c).pc := by
  have e : answer (bank t)=decide (count c (selects (p c.pc))=0) := by
    rw [h.gate.output]
    have a (n : Nat) : (!unary n 0)=decide (n=0) := by cases n <;> simp [unary]
    cases selects (p c.pc)
    · exact a c.y
    exact a c.x
  rw [Stored.choose,h.label,e,step]
  cases p c.pc <;> simp only [selects,branch,count,Bool.false_eq_true,
    if_false,if_true,decide_eq_true_eq]
  all_goals split <;> rfl

end Rule30.Two.Ray.Stored
