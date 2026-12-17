import Rule30.TrackLyricWestProbeTick

/-! Learn the single initialization time from site 0 alone. On round k
the needed calibration can have been prepared by raw tick 12 P 8^k.
Stop at the first empty answer in this deletion-only survey. The
commissioned meter carries none of the survey's correction table. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1300

def ports (p : CTS.Program) (f : Nat → Pair) :=
  Station.pair p (fun t => (f t).1)
def burn (p : CTS.Program) (f : Nat → Pair) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let q := burn p f k
    q+Queue.skip (3*k) ((Station.read p k q (ports p f k)).getD false)
def test (p : CTS.Program) (f : Nat → Pair) (k : Nat) :=
  Station.read p k (burn p f k) (ports p f k)
def found (p : CTS.Program) (f : Nat → Pair) (k : Nat) :=
  test p f k=none ∧ ∀j,j<k → test p f j≠none

variable {p : CTS.Program} {w v : Word} {k n m : Nat} {f g : Nat → Pair}

theorem remaining (h : k≤w.length) :
    burn p (trace p w) k+(Queue.body w+1)=scale k (w.drop k) := by
  induction k with
  | zero => rw [burn,List.drop_zero,scale,Nat.pow_zero];omega
  | succ k ih =>
    have d := ih (by omega)
    have a := Station.result p d
    change Station.read p k _ (ports p (trace p w) k)=_ at a
    obtain ⟨b,u,l⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (show 0<(w.drop k).length by rw [List.length_drop];omega))
    simp only [burn,a,l,List.head?_cons,Option.getD_some]
    rw [l] at d
    rw [Nat.add_right_comm,d,←launch,Queue.pop,←Nat.mul_succ,launch,←List.tail_drop,l]
    rfl

theorem available (h : k≤w.length) :
    test p (trace p w) k=(w.drop k).head? := Station.result p (remaining h)

theorem learned (p : CTS.Program) (w : Word) (k : Nat) :
    found p (trace p w) k ↔ k=w.length := by
  have y : test p (trace p w) w.length=none := by
    rw [available (Nat.le_refl _),List.drop_length]
    rfl
  have b (j : Nat) (l : j<w.length) : test p (trace p w) j≠none := by
    rw [available (by omega),Ne,List.head?_eq_none_iff]
    exact List.ne_nil_of_length_pos (by rw [List.length_drop];omega)
  constructor
  · rintro ⟨r,u⟩
    by_cases a : k<w.length
    · exact False.elim (b _ a r)
    by_cases l : w.length<k
    · exact False.elim (u _ l y)
    omega
  rintro rfl
  exact ⟨y,b⟩

theorem timely (p : CTS.Program) (k : Nat) :
    Station.deadline p k<Clock.boot p k := by
  rw [Station.deadline,Clock.boot,Nat.mul_assoc 12,Nat.mul_add,
    Nat.mul_one,←Nat.mul_assoc (period p)]
  have := positive p
  omega

theorem through (l : n≤k) : Station.time p (3*n+2)<Station.deadline p k := by
  rcases Nat.eq_or_lt_of_le l with u|u
  · rw [u];exact Station.sampled p _
  exact Nat.lt_trans (Station.order p (by omega)) (Station.sampled p _)

theorem causal (h : ∀t,t<Station.deadline p k → (f t).1=(g t).1) :
    found p f k ↔ found p g k := by
  have y (j : Nat) (l : j≤k) : ports p f j=ports p g j := by
    have b := through (p:=p) l
    have a := (Station.dates p j).1
    simp only [ports,Station.pair,h _ b,h _ (Nat.lt_trans a b)]
  have u (j : Nat) (l : j≤k) : burn p f j=burn p g j := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [burn,ih (by omega),y j (by omega)]
  have d (j : Nat) (l : j≤k) : test p f j=test p g j := by rw [test,test,u j l,y j l]
  unfold found
  rw [d _ (Nat.le_refl _)]
  exact and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun l =>
    by rw [d _ (Nat.le_of_lt l)]

end Rule30.TrackLyric.West.Probe
