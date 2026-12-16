import Rule30.DoubleRelayBobbinTrackFiringLate
import Rule30.DoubleRelayBobbinTrackFixedEscape

/-! Every phase is invoked on a high infinitely often in the
nonhalting case. In particular the variable rule grows the tape
repeatedly and each empty rule really sees a recurring high. -/
namespace Rule30.DoubleRelay.Bobbin.Track
set_option Elab.async false

namespace Alphabet
variable {α : Type} (a : Alphabet α) (c : Controller α) {w : List α}
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n))

include ne safe in
theorem full_visits (inf : ¬Halts (step c) (·=[]) w) (t : Nat) :
    ∃ n≥t,∀j<8,∃i,Fires (a.first c w) j (n+i) := by
  let f (i : Nat) := (iterateSource CTS.next (a.first c w) i).tape.length
  let k := ((List.range t).map f).foldr max 1
  have e (i : Nat) : iterateSource (step c) w i≠[] := fun h => inf ⟨i,h⟩
  have z : kind c (iterateSource (step c) w k)≠.halt := by
    intro b
    apply e (k+1)
    rw [iter_next,step,b]
  obtain ⟨n,v,run,p,d,_⟩ := a.expansion c ne safe k (e k)
  have r : t≤n := by
    apply Nat.le_of_not_lt
    intro h
    have b : f n≤k :=
      fold_high (List.mem_map.mpr ⟨n,List.mem_range.mpr h,rfl⟩)
    change (iterateSource CTS.next (a.first c w) n).tape.length≤k at b
    rw [run] at b
    have l := Nat.le_trans (a.loaded_length c v) b
    have g := Nat.le_mul_of_pos_right v.length (a.size_pos c)
    have x := Nat.le_trans (Nat.le_mul_of_pos_left (2^k) (Nat.succ_pos w.length)) d
    have s : k<2^k := Nat.lt_two_pow_self
    omega
  obtain ⟨u,q,_⟩ := trace c (a.extra c) ne (safe k (e k)) p
  refine ⟨n,r,fun j l => ?_⟩
  obtain ⟨i,b⟩ := a.all_fire c q z j l
  exact ⟨i,b.shift run⟩

include ne safe in
theorem recurs (hw : w≠[]) {j : Nat} (l : j<8) :
    Recurs (a.first c w) j ↔ ¬Halts (step c) (·=[]) w := by
  refine ⟨fun h e => h.infinite ((a.correct c ne hw safe).mpr e),?_⟩
  intro h t
  obtain ⟨n,r,f⟩ := a.full_visits c ne safe h t
  obtain ⟨i,v⟩ := f j l
  exact ⟨_,Nat.le_trans r (Nat.le_add_right n i),v⟩

end Alphabet

namespace Binary
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

theorem recurs {j : Nat} (l : j<8) :
    Recurs (CTS.initial (source p) (input p s)) j ↔
      ¬Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,h⟩ := Weave.Counter.Small.correct p s
  exact ((Weave.Counter.Small.symbols n).recurs _ (Weave.Counter.Small.nonempty p) safe
    (Weave.Counter.Small.present s) l).trans (not_congr h)

end Binary

namespace Fixed
variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem abundant : Abundant (beginState p s) ↔ ¬Halts (Two.step p) (Two.stopped p) s :=
  (Binary.abundant Universal.program (Universal.initial p s)).trans (not_congr (Universal.fixed p s))

theorem recurs {j : Nat} (l : j<8) :
    Recurs (beginState p s) j ↔ ¬Halts (Two.step p) (Two.stopped p) s :=
  (Binary.recurs Universal.program (Universal.initial p s) l).trans (not_congr (Universal.fixed p s))

theorem variable_recurs : Recurs (beginState p s) 5 ↔ ¬Halts (Two.step p) (Two.stopped p) s :=
  recurs p s (by decide)

end Fixed
end Rule30.DoubleRelay.Bobbin.Track
