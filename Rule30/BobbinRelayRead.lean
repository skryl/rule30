import Rule30.BobbinRelayStock

/-!
Raw NAND outputs on the same program before and after any positive
decision. Two ordinary Rule 30 ticks after a return, site 6 has
merged the two distinct positive states 2 and 4 into one bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Finite
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def clock (n : Nat) := 5525+period*n
abbrev Point := Nat × Int
def missed (k : Nat) : Point := (clock (3*k+2)+64233,2446)
def joined (k : Nat) : Point := (clock (3*k+3)+2,6)
def inverse (k : Nat) : Point := (clock (3*k+4),7)
def verdict (k : Nat) : Point := (clock (3*k+1)+1,3)
def begin : Point := (5525,7)
def sample (x : Row) (a : Point) := run x a.1 a.2

variable {x : Row} {w : Word} {p q b d : Bool} {k : Nat}

theorem slots (w : Word) (p q : Bool) (l : k≤(plan w).length) :
    Loaded (run (board w p q) (clock k)) ((plan w).drop k) (read (plan w) (code (p && q)) k) := by
  rw [clock,run_add]
  exact (initial w p q).after l

theorem located (l : k<w.length) :
    (plan w).drop (3*k+2)=letter w k::plan (w.drop (k+1)) := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp at l
    | cons d w => rfl
  | succ k ih =>
    cases w with
    | nil => simp at l
    | cons d w =>
      rw [show 3*(k+1)+2=3*k+2+3 by omega,plan,commands,
        List.drop_succ_cons,List.drop_succ_cons,List.drop_succ_cons]
      exact ih (by simpa using l)

theorem first (w : Word) (p q : Bool) : sample (board w p q) begin=(!(p && q)) := by
  have h := (initial w p q).cells.2.2
  exact h.trans (by cases (p && q) <;> decide)

theorem present (l : k<w.length) (p q : Bool) :
    Round (run (board w p q) (clock (3*k+2))) (stable (total w (p && q) k))
      (letter w k) (control (plan (w.drop (k+1)))) := by
  have h := slots (k:=3*k+2) w p q (by rw [size];omega)
  rw [located l,(firstTurn (b:=p && q) (.inl rfl) (Nat.le_of_lt l)).2.1] at h
  exact h

theorem current (l : k<w.length) (p q : Bool) :
    sample (board w p q) (missed k)=(!letter w k) := by
  change run _ (_+64233) 2446=_
  rw [run_add]
  exact (Lanes.exposed (present l p q)).1

theorem bit (y : Row) (g : Packet x y (stage b d)) : run x 2 6=(b || d) := by
  have z := g.word.after (m:=5) 2 (by cases b <;> cases d <;> decide)
  exact (z 4 (by decide)).symm.trans (by cases b <;> cases d <;> decide)

theorem merged (l : k<w.length) (p q : Bool) :
    sample (board w p q) (joined k)=(total w (p && q) k || letter w k) := by
  have h := slots (k:=3*k+3) w p q (by rw [size];omega)
  rw [(firstTurn (b:=p && q) (.inl rfl) (Nat.le_of_lt l)).2.2 l] at h
  change run _ (_+2) 6=_
  rw [run_add]
  exact bit _ h

theorem totalNext (l : k<w.length) (b : Bool) :
    total w b (k+1)=(total w b k || letter w k) := by
  rw [total,total,List.take_succ_eq_append_getElem l,letter,List.getElem?_eq_getElem l]
  generalize w.take k=u;generalize w[k]=d
  simp [Bool.or_assoc]

theorem negated (l : k<w.length) (p q : Bool) :
    sample (board w p q) (inverse k)=(!(total w (p && q) k || letter w k)) := by
  have h := slots (k:=3*(k+1)+1) w p q (by rw [size];omega)
  rw [(firstTurn (k:=k+1) (w:=w) (b:=p && q) (.inl rfl) (by omega)).1,totalNext l,
    show 3*(k+1)+1=3*k+4 by omega] at h
  exact h.cells.2.2.trans (by cases (total w (p && q) k || letter w k) <;> decide)

theorem final (y : Row) (g : Packet x y (second b)) : run x 1 3=b := by
  have z := g.word.after (m:=3) 1 (by cases b <;> decide)
  exact (z 2 (by decide)).symm.trans (by cases b <;> decide)

theorem decision (l : k≤w.length) (p q : Bool) :
    sample (board w p q) (verdict k)=total w (p && q) k := by
  have h := slots (k:=3*k+1) w p q (by rw [size];omega)
  rw [(firstTurn (b:=p && q) (.inl rfl) l).1] at h
  change run _ (_+1) 3=_
  rw [run_add]
  exact final _ h

end Rule30.ForwardLoom.Bobbin.Relay.Finite
