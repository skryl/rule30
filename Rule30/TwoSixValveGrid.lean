import Rule30.TwoSixValveCursorLoop

/-!
One fixed-length control block for each instruction. A label-zero
auxiliary record contains one halt bit and enough high zeros to
compensate for the variable length of the actual destination label.
The old record and the new arithmetic record remain intact.
-/
namespace Rule30.Two.Six.Valve.Grid
open Ray (Table Label)
open Ray.Field (Board)
open Log (Holds Entry address labels raw)

variable {m : Nat}

def bit (p : Table m) (q : Label m) := Ray.done (p q)
def pad (q : Label m) := List.replicate (m-q.val) 0
def guard (p : Table m) (q : Label m) : Entry m := (0,(bit p q).toNat::pad q)
def block (p : Table m) (q : Label m) := raw (guard p q)++labels q

theorem valid (p : Table m) (q : Label m) : Log.valid (guard p q) := by
  constructor
  · simp [guard]
  intro i
  cases i with
  | zero => change (bit p q).toNat<6;cases bit p q <;> decide
  | succ i =>
    change data (pad q) i<6
    by_cases l : i<(pad q).length
    · rw [data,List.getElem?_eq_getElem l,Option.getD_some]
      simp only [pad,List.getElem_replicate]
      decide
    rw [data,List.getElem?_eq_none (by omega),Option.getD_none]
    decide

theorem size (p : Table m) (q : Label m) : (block p q).length=m+3 := by
  simp only [block,raw,guard,labels,pad,List.length_append,List.length_replicate,
    List.length_cons,Fin.val_zero]
  omega

theorem legal (p : Table m) (q : Label m) : Log.legal (block p q) :=
  Log.legal_both.mpr ⟨(valid p q).raw,Log.label_legal _⟩

def send (s : Board) (o i : Nat) : List Nat → Board
  | [] => s
  | d::v => send (paint s (address o i) (Log.target d) 6) o (i+1) v

variable {o : Nat} {s : Board} {w v : List Nat}

theorem send_eq (h : Holds s o w) (a : Log.legal v) :
    send s o w.length v=Log.send s o v := by
  induction v generalizing w s with
  | nil => rfl
  | cons d v ih =>
    obtain ⟨b,g⟩ := Log.legal_cons.mp a
    have e := ih (h.write b) g
    rw [List.length_append,List.length_singleton] at e
    rw [send,Log.send_cons,←e,Log.write,Log.delay,h.limit]
    rfl

def alarm (o i : Nat) := address o (i+1)

theorem flag {p : Table m} {q : Label m} (h : Holds s o (w++raw (guard p q)++v)) :
    s.read (alarm o w.length)=bit p q := by
  have x : raw (guard p q)=[6]++(bit p q).toNat::pad q := rfl
  rw [x,←List.append_assoc w] at h
  have a := h.word (w.length+1) (by simp)
  rw [List.getElem_append_left (by simp),List.getElem_append_right (by simp)] at a
  simp only [List.length_append,List.length_singleton,Nat.sub_self,List.getElem_cons_zero] at a
  exact (show ∀ a b c d : Bool, Log.triple a b c=d.toNat → a=d by decide) _ _ _ _ a

theorem bit_iff (p : Table m) (q : Label m) : bit p q=true ↔ p q=.halt := by
  unfold bit
  cases p q <;> simp [Ray.done]

end Rule30.Two.Six.Valve.Grid
