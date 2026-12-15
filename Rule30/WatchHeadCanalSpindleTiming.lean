import Rule30.WatchHeadCanalSpindleCarry

/-! Distinguishing the two generated arrivals. At 83 the same
literal low is necessary on both tapes. At 331 the later tap still
matters to 101, while the oscillator's first loss on 100 is already
out of reach. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
open Watched.Control.Seven.Edge.Sound (face beat alarmBit alarmBit_iff ordinary)

private theorem missed {q : Fast.Clock} {t k : Nat} {v : List Bool}
    (e : q.E+t=Binary.age k (false::v)) (l : (false::v).length≤k) :
    ¬Binary.Mark q [2,0] 1 (q.row t) := by
  rintro ⟨i,w,_,u⟩
  have b : (false::v).length≤Binary.capacity q 2 k := by
    rw [Binary.capacity,Nat.mul_one]
    omega
  have a := ((Binary.parsed q e b i _).mp u).2
  exact Bool.false_ne_true (List.cons.inj a).1.symm

theorem windows (c : Bool) :
    let q := sender (mixed c)
    (Binary.Mark q [2,0] 1 (q.row 83) ↔ c=false) ∧
    (Binary.Mark q [2,0] 1 (q.row 331) ↔ c=true) := by
  cases c
  · exact ⟨iff_of_true (physical _ (show positive (mixed false)=true by rfl)).1 rfl,
      iff_of_false (missed (k:=5) (v:=[false]) rfl (by decide)) (by decide)⟩
  exact ⟨iff_of_false (missed (k:=4) (v:=[]) rfl (by decide)) (by decide),
    iff_of_true (physical _ (show positive (mixed true)=true by rfl)).1 rfl⟩

private theorem cone {x y : Row} {p : Int} (a : ∀i<p,x i=y i) (n : Nat) (j : Int)
    (l : j+↑n<p) : run x n j=run y n j := by
  induction n generalizing j with
  | zero => exact a _ (by omega)
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih j (by omega),ih (j+1) (by omega)]

private theorem face_cone {x y : Row} {p : Int} (a : ∀i<p,x i=y i) (n : Nat)
    (l : ↑n<p) : face (run x n)=face (run y n) :=
  Prod.ext (cone a n (-3) (by omega)) (Prod.ext (cone a n (-2) (by omega))
    (Prod.ext (cone a n (-1) (by omega)) (cone a n 0 (by omega))))

theorem insensitive (t : Nat) (l : t≤493) :
    face (history (mixed false) 331 29 t)=face (run (start (mixed false)) t) := by
  rw [history]
  split
  · rfl
  let x := run (start (mixed false)) 331
  let y := altered (mixed false) 331 29
  have g : ∀i<361,y i=x i := by
    intro i h
    unfold y x
    rw [altered,flip,trial,if_neg (by omega)]
  have e : run (start (mixed false)) t=run x (t-331) := by
    unfold x
    rw [←run_add,Nat.add_sub_cancel' (by omega)]
  rw [e]
  exact face_cone g (t-331) (by omega)

theorem select :
    (∀c,Intact (mixed c) 83 29) ∧
    Intact (mixed true) 331 29 ∧
    (∀t<493,face (history (mixed false) 331 29 t)=beat t) ∧
    alarmBit.fires (history (mixed false) 331 29 493) := by
  have h := sound (mixed false) rfl
  refine ⟨fun c => (generated c).2.2,veto (mixed true) rfl,?_,?_⟩
  · intro t l
    rw [insensitive t (Nat.le_of_lt l)]
    exact h.before t l
  rw [alarmBit_iff,insensitive 493 (Nat.le_refl _)]
  exact h.actual

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
