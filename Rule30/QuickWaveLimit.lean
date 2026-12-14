import Rule30.QuickSeven
import Rule30.Stream

/-!
A stationary receiver may take a deadline. Its left patch depends
only on this deadline. An arrival by that tick reports at its actual
arrival time. If it comes later, the receiver never reports.
-/
namespace Rule30.Quick.Seven

def tape (limit : Nat) :=
  List.ofFn (fun i : Fin (limit+1) => base i.val 0)
def patch (limit : Nat) := Stream.prescribe (tape limit) (base 0)
def accept (limit : Nat) (x : Row) : Row := fun i =>
  if i≤0 then patch limit i else x i

theorem tail (limit : Nat) (x : Row) (i : Int) (hi : i≤ -4*((limit:Int)+1)) :
    accept limit x i=decide (i%2=0) := by
  rw [accept,if_pos (by omega),patch,Stream.prescribe_left _ _ _ (by
    simp only [tape,List.length_ofFn];omega)]

theorem timer (limit t : Nat) : run (patch limit) t 0=
    if t≤limit then base t 0 else true := by
  rw [patch,Stream.prescribe_trace]
  split
  · rw [List.getElem?_eq_getElem (by simp only [tape,List.length_ofFn];omega)]
    simp only [tape,List.getElem_ofFn,Option.getD_some]
  rw [List.getElem?_eq_none (by simp only [tape,List.length_ofFn];omega)]
  rfl

def Left (x y : Row) := ∀ i≤(0:Int), x i=y i
def Right (x y : Row) := ∀ i>(0:Int), x i=y i

variable {x y : Row}

private theorem Left.hold (h : Left x y) (a : ¬Watched.alarm.fires x)
    (b : ¬Watched.alarm.fires y) : Left (step x) (step y) := by
  intro i hi
  rw [step,step,h _ (by omega),h _ hi]
  by_cases e : i=0
  · subst i
    rw [Watched.alarm_iff,h 0 (by omega)] at a
    rw [Watched.alarm_iff] at b
    cases u : y 0 with
    | true => simp [localRule]
    | false =>
      have r := Bool.eq_false_iff.mpr (fun v => a ⟨u,v⟩)
      have s := Bool.eq_false_iff.mpr (fun v => b ⟨u,v⟩)
      rw [show (0:Int)+1=1 by decide,r,s]
  rw [h _ (by omega)]

private theorem Right.hold (h : Right x y) (a : x 0=y 0) : Right (step x) (step y) := by
  intro i hi
  have p : x (i-1)=y (i-1) := by
    by_cases e : i-1=0
    · rw [e,a]
    exact h _ (by omega)
  rw [step,step,p,h _ hi,h _ (by omega)]

private theorem normal (limit t : Nat) (ht : t≤limit) :
    Right (run (patch limit) t) (base t) := by
  induction t with
  | zero => exact Stream.prescribe_right (tape limit) (base 0)
  | succ t ih =>
    rw [run,←evolve]
    exact (ih (by omega)).hold (by rw [timer,if_pos (by omega)])

private theorem safe (limit t : Nat) : ¬Watched.alarm.fires (run (patch limit) t) := by
  rw [Watched.alarm_iff,timer]
  split
  · rename_i a
    rw [normal limit t a 1 (by decide),←Watched.alarm_iff]
    exact quiet t
  simp

private theorem joint (a : Left x (base 0)) (limit t : Nat)
    (q : ∀ j<t, j≤limit → ¬Watched.alarm.fires (run x j)) :
    Left (run (accept limit x) t) (run (patch limit) t) ∧
      (t≤limit → Right (run (accept limit x) t) (run x t) ∧ Left (run x t) (base t)) := by
  induction t with
  | zero => exact ⟨fun _ e => if_pos e,fun _ => ⟨fun _ e => if_neg (by omega),a⟩⟩
  | succ t ih =>
    obtain ⟨l,r⟩ := ih (fun j hj => q j (by omega))
    have e (m : t≤limit) : run (accept limit x) t 0=run x t 0 := by
      rw [l _ (by decide),timer,if_pos m,(r m).2 _ (by decide)]
    constructor
    · rw [run,run]
      apply l.hold _ (safe limit t)
      by_cases lo : t≤limit
      · rw [Watched.alarm_iff,e lo,(r lo).1 _ (by decide),←Watched.alarm_iff]
        exact q t (by omega) lo
      rw [Watched.alarm_iff,l _ (by decide),timer,if_neg lo]
      simp
    intro lo
    obtain ⟨u,v⟩ := r (by omega)
    rw [run,run,←evolve]
    exact ⟨u.hold (e (by omega)),v.hold (q t (by omega) (by omega)) (quiet t)⟩

theorem read (a : Left x (base 0)) (limit t : Nat)
    (q : ∀ j<t, j≤limit → ¬Watched.alarm.fires (run x j)) :
    Watched.alarm.fires (run (accept limit x) t) ↔ t≤limit ∧ Watched.alarm.fires (run x t) := by
  obtain ⟨l,r⟩ := joint a limit t q
  rw [Watched.alarm_iff,l _ (by decide),timer]
  by_cases ht : t≤limit
  · rw [if_pos ht,(r ht).1 _ (by decide),Watched.alarm_iff,(r ht).2 0 (by decide)]
    simp [ht]
  simp [ht]

theorem First.deadline {d : Nat} (h : First x d) (a : Left x (base 0)) (limit : Nat) :
    (d≤limit → First (accept limit x) d) ∧
      (limit<d → ¬Watched.alarm.eventually (accept limit x)) := by
  constructor
  · intro hi
    exact ⟨(read a _ _ (fun _ v _ => h.2 _ v)).mpr ⟨hi,h.1⟩,
      fun t ht p => h.2 t ht ((read a _ _ (fun _ v _ => h.2 _ (by omega))).mp p).2⟩
  rintro lo ⟨t,p⟩
  obtain ⟨q,v⟩ := (read a _ _ (fun _ _ z => h.2 _ (by omega))).mp p
  exact h.2 t (by omega) v

theorem First.byLimit {d : Nat} (h : First x d) (a : Left x (base 0)) (limit : Nat) :
    Watched.alarm.eventually (accept limit x) ↔ d≤limit := by
  by_cases p : d≤limit
  · exact iff_of_true ⟨d,((h.deadline a limit).1 p).1⟩ p
  exact iff_of_false ((h.deadline a limit).2 (by omega)) p

end Rule30.Quick.Seven
