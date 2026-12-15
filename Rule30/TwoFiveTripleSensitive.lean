import Rule30.TwoFiveTripleEdit

/-!
Every digit of every write participates in the equality-to-two
test. After one intervention, the complete suffix still executes
and yields a packet outside the accepting label.
-/
namespace Rule30.Two.Feedback.Five.Triple.Edit
open Recurrent Control Rule30.Packet Routing.Op
open PairLatch (value)
set_option Elab.async false

def expected (p : Stage) := 2-p.val
def Off (p : Stage) (s : State) :=
  if p=1 then s=1 else p=2 ∧ (s=1 ∨ s=3 ∨ s=4)

instance (p : Stage) (s : State) : Decidable (Off p s) := by unfold Off;infer_instance

private theorem order (p : Stage) (d : Bool) (w : List Bool)
    (h : value (d::w)=expected p) : d=bit p ∧ value w=expected (advance p) := by
  rw [value] at h
  have e : ∀ i : Stage, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases e p with rfl|rfl|rfl <;> cases d <;> simp [advance,expected,bit] at * <;> omega

theorem correct (p : Stage) :
    (gate p (bit p)).action (entryState p)=entryState (advance p) := by
  rw [apply_gate];decide +revert +kernel

theorem wrong (p i : Stage) : Off (advance p) (out p i) :=
  by decide +revert +kernel

theorem maintain (p : Stage) (s : State) (a : Off p s) :
    Off (advance p) ((gate p (bit p)).action s) := by
  rw [apply_gate];decide +revert +kernel

theorem absent (p : Stage) (s : State) (w : List Bool) (a : Off p s)
    (e : value w=expected p) : Off (final p w.length) ((serial p w).action s) := by
  induction w generalizing p s with
  | nil => exact a
  | cons d w ih =>
    obtain ⟨r,z⟩ := order p d w e
    rw [serial,Device.apply_seq,List.length_cons,final,r]
    exact ih _ _ (maintain _ _ a) z

theorem wanted (p : Stage) (w : List Bool) (e : value w=expected p) :
    (serial p w).action (entryState p)=entryState (final p w.length) := by
  induction w generalizing p with
  | nil => rfl
  | cons d w ih =>
    obtain ⟨r,z⟩ := order p d w e
    rw [serial,Device.apply_seq,List.length_cons,final,r,correct,ih _ z]

theorem suffix_time (p : Stage) (m n : Nat) :
    turns p (m+n)=turns p m+turns (final p m) n ∧
    final p (m+n)=final (final p m) n := by
  induction m generalizing p with
  | zero => simp [turns,final]
  | succ m ih =>
    rw [Nat.succ_add,turns,turns,final,final,(ih _).1,(ih _).2,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

variable {p i : Stage} {x y : Row} {w u v : List Bool} {d : Bool}

theorem at_digit (a : (serial p (u++d::v)).Live x y (entryState p))
    (e : value (u++d::v)=expected p) :
    let r := final p u.length
    (gate r (bit r)).Live (frame x (turns p u.length)) (Dense.load (serial (advance r) v).tape y)
      (entryState r) ∧ value v=expected (advance r) := by
  induction u generalizing p x with
  | nil =>
    rw [List.nil_append] at a e
    obtain ⟨r,z⟩ := order p d v e
    subst d
    rw [List.length_nil,turns,frame_zero]
    exact ⟨(Device.Live.split (d:=gate p (bit p)) (e:=serial (advance p) v) a).1,z⟩
  | cons b u ih =>
    rw [List.cons_append] at a e
    obtain ⟨r,z⟩ := order p b _ e
    subst b
    have h := (Device.Live.split (d:=gate p (bit p))
      (e:=serial (advance p) (u++d::v)) a).2
    rw [duration,correct] at h
    rw [List.length_cons,turns,frame_add,final]
    exact ih h z

def endRow (x : Row) (p : Stage) (n j : Nat) (i : Stage) :=
  frame (resume (frame x (turns p j)) (final p j) i) (turns p n-turns p (j+1))

theorem edited (a : (serial p w).Live x y (entryState p)) (e : value w=expected p)
    (m : w=u++d::v) (i : Stage) :
    ∃ s, Held (endRow x p w.length u.length i) y s ∧ Off (final p w.length) s := by
  subst w
  obtain ⟨g,t⟩ := at_digit a e
  have z := gate_flip g i
  let r := advance (final p u.length)
  have b := (serial r v).run z
  have l := suffix_time p u.length (v.length+1)
  have f := suffix_time p u.length 1
  rw [endRow,List.length_append,List.length_cons,l.1,f.1,l.2]
  simp only [turns,final,Nat.add_zero]
  rw [←Nat.add_assoc,Nat.add_sub_cancel_left,←duration_all (advance (final p u.length)) v]
  exact ⟨_,b,absent _ _ _ (wrong _ _) t⟩

theorem moved (x : Row) (p : Stage) (i : Stage) :
    resume x p i=fun j =>
      run (flip x i) (13*(cost p-1)-age i) (j-6*↑(cost p-1:Nat)) := by
  funext j
  have t : 2≤cost p := (by decide : ∀ k : Stage, 2≤cost k) _
  have b : age i≤4 := by unfold age;omega
  rw [resume,frame]
  unfold exit
  rw [translate,←run_add]
  congr 1 <;> omega

end Rule30.Two.Feedback.Five.Triple.Edit
