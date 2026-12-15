import Rule30.TwoFeedbackParityRun

/-!
A bound on the left extent of the clock ending at an alternating
wall. Inverting one 13-tick command costs at most 72 additional
sites. Thus every initial board uses the same two-periodic left
tail and blank right tail.
-/
namespace Rule30.Two.Feedback.Parity
open Wall Recurrent Recurrent.Line Routing.Op
open Plan.ShortAlarm (EqualPair)

private theorem stable {r : Row} {d : Int} (h : ∀ j<d, ¬EqualPair r j)
    (i : Int) (t : Nat) (l : i+t<d) : run r t i=r i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    have g := h (i-1) (by omega)
    have p := h i (by omega)
    rw [EqualPair,Int.sub_add_cancel] at g
    rw [EqualPair] at p
    cases a : r (i-1) <;> cases b : r i <;> cases c : r (i+1) <;>
      simp [a,b,c,localRule] at g p ⊢

theorem clock_tail_stripe (k : Nat) (i : Int) (l : i< -72*k) :
    Line.clock k stripe i=stripe i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    let r := Line.clock (k+1) stripe
    have g (j : Int) (u : j< -72*k-6) : run r 13 j=stripe j := by
      have e := (Routing.Op.ready safe (Line.clock k stripe)).2 (j+6) (by omega)
      change run r 13 (j+6+13-19)=_ at e
      rw [show j+6+13-19=j by omega,ih _ (by omega)] at e
      rw [e]
      unfold stripe
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
    have f : ∀ j : Int, j< -72*k-59 → ¬EqualPair r j := by
      intro j u p
      obtain ⟨s,lo,hi,v⟩ := Plan.ShortAlarm.advance p 13
      rw [EqualPair,g _ (by omega),g _ (by omega)] at v
      exact adjacent s v
    exact (stable f i 13 (by omega)).symm.trans (g _ (by omega))

def raw (x : Nat) (b : Bool) := Feedback.seed (Line.clock (44*x) stripe) b

theorem compiled (x : Nat) (b : Bool) : Ready (raw x b) x b := start _ _

def input (x : Nat) (b : Bool) := b::List.replicate x true

def row (w : List Bool) := board (raw w.tail.length (w.headD false)) w.tail.length

def period : Period := ⟨[true,false],by decide⟩

def encoding := patch period (fun w => -2904*w.tail.length) (fun w => 3168*w.tail.length+102) row

theorem encoding_row (w : List Bool) : encoding.row w=row w := by
  apply patched
  · intro i hi
    rw [row,board,place,raw,Feedback.seed,if_pos (by omega),clock_tail_stripe _ _ (by omega)]
    let j := (-2904*(w.tail.length:Int)-i-1).toNat
    change period.read j=_
    have e : period.read j=decide (j%2=0) := by
      have p : ∀ k : Fin period.bits.length, period.bits.get k=decide (k.val=0) := by decide
      exact p ⟨_,Nat.mod_lt j period.positive⟩
    rw [e,stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    rw [row,board,place,raw,Feedback.seed,if_neg (by omega),if_neg (by omega)]

theorem launch (x : Nat) (b : Bool) : encoding.row (input x b)=board (raw x b) x := by
  rw [encoding_row]
  simp [input,row,List.headD]

theorem pulse (x : Nat) (b : Bool) (t : Nat) :
    detector.fires (run (encoding.row (input x b)) t) ↔ t=572*x+4 ∧ result x b=false := by
  rw [launch]
  exact (compiled x b).alarm t

theorem changes_outcome (x : Nat) (b : Bool) (n : Nat) (h : n<x) :
    let u := encoding.row (input x b)
    run u (572*n+4) (center (x-n)+72)=(!result n b) ∧
    (detector.eventually (interrupt u x n) ↔ ¬detector.eventually u) := by
  rw [launch]
  exact (compiled x b).any_pass n h

end Rule30.Two.Feedback.Parity
