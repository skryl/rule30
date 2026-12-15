import Rule30.ForwardLoomDuelExact

/-! Positive-duration simulation on the displayed family, with
all launches before a mark related at actual raw Queue times. -/
namespace Rule30.SparseTag.Duel
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (silent)
open ForwardLoom.Duel (Layout)
open Focus.Path (state)

variable {m n : Nat} {b : Bool} {i : Nat}

def reached (m n : Nat) (b : Bool) (i : Nat) :=
  run (start m n b) (Couple.stamp target (raw m n b) i)

inductive Rel : State → Row → Prop where
  | launch (m n : Nat) (b : Bool) (i : Nat) (h : Couple.Path target (raw m n b) i) :
      Rel (state program (raw m n b) i) (reached m n b i)
  | empty {c : State} {x : Row} (a : CTS.halted c) (z : ¬Prefix.alarm.eventually x) : Rel c x

theorem before (h : Couple.Path target (raw m n b) i)
    (a : Reaches (CTS.initial program (raw m n b))) :
    Couple.stamp target (raw m n b) i<markTime m n b := by
  obtain ⟨j,l,e⟩ := (due _).mp a
  have u : i≤j := Nat.le_of_not_lt (fun r => (h j r).2 e)
  have v := Couple.bounded target (raw m n b) i (deadline (raw m n b).length+3) (by omega)
  rw [length] at v
  change Couple.stamp target (raw m n b) i≤budget (size m n) at v
  rw [time,duration]
  have min : budget (size m n)≤min (arm (size m n) m) (arm (size m n) n) := by
    unfold arm
    omega
  omega

theorem clear (h : Couple.Path target (raw m n b) i) :
    ∀ t<Couple.stamp target (raw m n b) i,¬Prefix.alarm.fires (run (start m n b) t) := by
  intro t g a
  have e := (exact m n b).mp ⟨_,a⟩
  exact ((report m n b).1 e).2 t (Nat.lt_trans g (before h e)) ((Prefix.fires _).mp a)

variable {c : State} {x : Row}

theorem marked (h : Rel c x) (e : Mark c) : Prefix.alarm.eventually x := by
  cases h with
  | empty a _ => exact False.elim (silent (p:=target) a 0 e)
  | launch m n b i h =>
    have z : Reaches (CTS.initial program (raw m n b)) := ⟨i,e⟩
    refine ⟨markTime m n b-Couple.stamp target (raw m n b) i,?_⟩
    rw [reached,←run_add,Nat.add_sub_of_le (Nat.le_of_lt (before h z)),Prefix.fires]
    exact ((report m n b).1 z).1

theorem rest (a : CTS.halted c) (z : ¬Prefix.alarm.eventually x) :
    ∃ t,0<t ∧ Rel (CTS.next c) (run x t) ∧ ∀ j<t,¬Prefix.alarm.fires (run x j) := by
  rw [show CTS.next c=c by rw [CTS.next,a]]
  exact ⟨1,by decide,Rel.empty a (fun ⟨k,e⟩ => z ⟨1+k,by rw [run_add];exact e⟩),
    fun j _ g => z ⟨j,g⟩⟩

theorem advance (h : Rel c x) (e : ¬Mark c) :
    ∃ t,0<t ∧ Rel (CTS.next c) (run x t) ∧ ∀ j<t,¬Prefix.alarm.fires (run x j) := by
  cases h with
  | empty a z => exact rest a z
  | launch m n b i h =>
    by_cases z : CTS.halted (state program (raw m n b) i)
    · apply rest z
      rintro ⟨t,r⟩
      rw [reached,←run_add] at r
      obtain ⟨j,f⟩ := (exact m n b).mp ⟨_,r⟩
      by_cases a : j<i
      · exact (h j a).2 f
      rw [show j=i+(j-i) by omega,Focus.Path.plus] at f
      exact silent (p:=target) z _ f
    have a : Couple.Path target (raw m n b) (i+1) := by
      intro j l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with d|rfl
      · exact h j d
      exact ⟨z,e⟩
    have u : Couple.stamp target (raw m n b) i<Couple.stamp target (raw m n b) (i+1) :=
      Nat.mul_lt_mul_of_pos_left
        (Focus.Path.earlier (loaded m n b) rfl a.live (by omega : i<i+1))
        (Focus.Path.seed program).positive
    refine ⟨Couple.stamp target (raw m n b) (i+1)-Couple.stamp target (raw m n b) i,
      by omega,?_,?_⟩
    · rw [reached,←run_add,Nat.add_sub_of_le (by omega),←Focus.Path.successor]
      exact Rel.launch m n b (i+1) a
    intro j l
    rw [reached,←run_add]
    exact clear a _ (by omega)

def simulation : Simulation (@CTS.next program) target.marked Prefix.alarm where
  Rel := Rel
  finish := marked
  advance := advance

theorem initialized (m n : Nat) (b : Bool) :
    simulation.Rel (CTS.initial program (raw m n b)) (code.row (raw m n b)) := by
  have a : reached m n b 0=code.row (raw m n b) := by
    simp [reached,Couple.stamp,Focus.Path.elapsed,state,iterateSource,CTS.initial,run,start]
  rw [←a]
  exact Rel.launch m n b 0 (by intro _ l;omega)

end Rule30.SparseTag.Duel
