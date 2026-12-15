import Rule30.ForwardLoomDuelSimulation

/-! With first token D, a later marked moving launch can lie
strictly between the physical sample and both arrivals. -/
namespace Rule30.SparseTag.Duel
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (silent)
open Focus.Path (state live)

def arrivalTime (m n : Nat) (b : Bool) :=
  (plan m n b).ticks+15+286*min (arm (size m n) m) (arm (size m n) n)

variable (m n : Nat) (b : Bool)

theorem prior : Couple.Path target (raw m n b) (index m n) := by
  intro i hi
  refine ⟨valid m n b i hi,?_⟩
  intro h
  by_cases e : i<size m n
  · have a := (load (line m n b)).alarm []
    rw [List.append_nil] at a
    rw [←length m n b] at e
    exact a.mpr ⟨i,e,h⟩
  have a := (Focus.Path.reaches (p:=program) (w:=raw m n b) (k:=i)
    (fun j l => valid m n b j (by omega))).1
  have r := congrArg Fin.val (a.symm.trans h.1)
  change (3*i)/3%14=3 at r
  dsimp [index,size] at hi e
  omega

theorem sampled : Mark (state program (raw m n b) (index m n)) ↔ b=true := by
  rw [generated]
  change (target.mark=target.mark ∧ some b=some true) ↔ _
  simp

theorem firstWithin (h : Reaches (CTS.initial program (raw m n b))) :
    ∃ i<deadline (size m n), Mark (state program (raw m n b) i) ∧
      Couple.Path target (raw m n b) i := by
  have a := (due _).mp h
  rw [length] at a
  generalize deadline (size m n)=d at a ⊢
  induction d with
  | zero => obtain ⟨_,s,_⟩ := a;omega
  | succ d ih =>
    by_cases z : Due (CTS.initial program (raw m n b)) d
    · obtain ⟨i,l,e,p⟩ := ih z
      exact ⟨i,by omega,e,p⟩
    obtain ⟨i,l,e⟩ := a
    refine ⟨i,l,e,fun j g => ⟨?_,fun f => z ⟨j,by omega,f⟩⟩⟩
    intro f
    rw [show i=j+(i-j) by omega,Focus.Path.plus] at e
    exact silent (p:=target) f _ e

theorem chronology (u : m≠n) :
    ∃ i, index m n<i ∧ Mark (state program (raw m n false) i) ∧
      Couple.Path target (raw m n false) i ∧
      (plan m n false).ticks<Couple.stamp target (raw m n false) i ∧
      Couple.stamp target (raw m n false) i<arrivalTime m n false ∧
      arrivalTime m n false<markTime m n false := by
  obtain ⟨i,l,e,p⟩ := firstWithin m n false ((source ..).mpr (.inl u))
  have g : index m n<i := by
    rcases Nat.lt_trichotomy i (index m n) with a|a|a
    · exact False.elim ((prior m n false i a).2 e)
    · rw [a] at e
      cases (sampled m n false).mp e
    exact a
  refine ⟨i,g,e,p,?_,?_,?_⟩
  · rw [timed]
    exact Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded m n false) rfl p.live g)
      (Focus.Path.seed program).positive
  · have a := Couple.bounded target (raw m n false) i (deadline (size m n)+3) (by omega)
    rw [length] at a
    change Couple.stamp target (raw m n false) i≤budget (size m n) at a
    unfold arrivalTime arm
    omega
  rw [time,duration,arrivalTime,if_neg u]
  omega

end Rule30.SparseTag.Duel
