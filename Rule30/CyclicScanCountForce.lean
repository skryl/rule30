import Rule30.CyclicScanCountContact

/-! A single flip can advance the first report to any earlier trial, including on a permanently silent control. Both alarms are tested from the original time zero, also across the edit. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter (splice)
open CyclicBank (edit)

def altered (x : Row) (a : Nat) := splice (run x) a (edit (run x a) 149)
def verticalAt (y : Echo.Motion) (t : Nat) :=
  ∀ b : Fin 7, y (t+b.val) (-13)=decide (b.val=3)
def reports (y : Echo.Motion) (t : Nat) :=
  (Balance.detector.fires (y t) ∧ ∀s,s<t → ¬Balance.detector.fires (y s)) ∧
  (verticalAt y (t+42) ∧ ∀s,s<t+42 → ¬verticalAt y s)

theorem edge (x : Row) (s : Nat) (j : Int) (l : j+↑s<149) :
    run (edit x 149) s j=run x s j := by
  induction s generalizing j with
  | zero => rw [run,run,edit,if_neg (by omega)]
  | succ s ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem straddle (x : Row) {a t : Nat} (l : t<a) :
    verticalAt (altered x a) t ↔ Column.seen x t := by
  have z (b : Fin 7) : altered x a (t+b.val) (-13)=run x (t+b.val) (-13) := by
    by_cases g : t+b.val<a
    · rw [altered,splice.left g]
    obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt g)
    rw [e,altered,splice.right,run_add,edge _ _ _ (by omega)]
  simp only [verticalAt,Column.seen,z]

theorem advance (x : Row) (a : Nat) (h : Idle (run x a))
    (g : ∀t,t<a → ¬Balance.detector.fires (run x t) ∧ ¬Column.seen x t) :
    run x a 149=false ∧ reports (altered x a) (a+1020) := by
  obtain ⟨q,b⟩ := h.trigger
  have p := Start.first b
  have v := Start.earliest b
  refine ⟨q,⟨?_,?_⟩,?_,?_⟩
  · rw [altered,splice.right]
    exact p.1
  · intro t l e
    by_cases r : t<a
    · rw [altered,splice.left r] at e
      exact (g t r).1 e
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt r)
    rw [altered,splice.right] at e
    have := p.2 s e
    omega
  · intro i
    rw [show a+1020+42+i.val=a+(1062+i.val) by omega,altered,splice.right]
    exact v.1 i
  intro t l e
  by_cases r : t<a
  · exact (g t r).2 ((straddle x r).mp e)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt r)
  apply v.2 s (by omega)
  intro i
  have z := e i
  rw [Nat.add_assoc,altered,splice.right] at z
  exact z

theorem forced (w : List Bool) (r i : Nat) (l : i<r) (d : i<w.count true) :
    let x := (Balance.code r).row w
    let a := trial w.length i
    run x a 149=false ∧ reports (altered x a) (a+1020) := by
  rw [Balance.encoded]
  apply advance _ _ (waiting l d)
  intro t b
  by_cases k : w.count true<r
  · have h := earliest k
    refine ⟨?_,h.2 _ (by unfold Balance.arrival trial at *;omega)⟩
    rw [←Balance.encoded]
    intro q
    have z := (HiddenTile.Balance.earliest k).2 t q
    unfold Balance.arrival trial at *;omega
  exact ⟨Balance.silent (Nat.le_of_not_gt k) t,silent (Nat.le_of_not_gt k) t⟩

theorem pins (k : Nat) (v : List Bool) (i : Nat)
    (l : i≤(encode v).length) (h : i≤amount (encode v)) :
    let a := trial (width k (encode v).length) i
    run ((code k).row v) a 149=decide (amount (encode v)=i) := by
  rw [encoded,Balance.encoded]
  dsimp only
  rw [tape,←(size k (encode v)).1,←(size k (encode v)).2]
  by_cases z : (bits k (encode v)).count true=i
  · rw [decide_eq_true z]
    exact due (by unfold depth;omega) z
  rw [decide_eq_false z]
  have b : i<(bits k (encode v)).count true := by rw [(size _ _).2] at *;omega
  exact (waiting (r:=depth v) (by unfold depth;omega) b).trigger.1

theorem earlier (k : Nat) (v : List Bool) (i : Nat)
    (l : i≤(encode v).length) (h : i<amount (encode v)) :
    let x := (code k).row v
    let a := trial (width k (encode v).length) i
    run x a 149=false ∧ reports (altered x a) (date k (encode v).length i) := by
  have z := forced (tape k v) (depth v) i (by unfold depth;omega)
    (by rw [tape,(size _ _).2];exact h)
  dsimp only at z
  rw [←encoded,show (tape k v).length=width k (encode v).length from (size _ _).1] at z
  rw [show trial (width k (encode v).length) i+1020=date k (encode v).length i by
    unfold trial date;omega] at z
  exact z

end Rule30.CyclicScan.Count
