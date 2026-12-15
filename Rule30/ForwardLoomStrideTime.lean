import Rule30.ForwardLoomStrideRun

/-! One length fixes the physical sampling time. Even after
rescaling the Queue, every initial mark precedes both arrivals. -/
namespace Rule30.SparseTag.Sync
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Duel (Layout Outcome)
open Focus.Path (state elapsed seed)
open Duel (raw)

def stamp (m n : Nat) (b : Bool) (i : Nat) :=
  (clock m n b).P*elapsed program (raw m n b) i

def lag (m n : Nat) :=
  15+(286*min (distance (Duel.size m n) m) (distance (Duel.size m n) n)+if m=n then 53 else 42)

variable (m n : Nat) (b : Bool)

theorem schedule : stamp m n b (Duel.index m n)=ticks (Duel.size m n) := by
  rw [stamp,←Duel.age,timing]

theorem time : signal m n=ticks (Duel.size m n)+lag m n := by
  simp only [signal,Layout.signal,plan,layout,Layout.ticks,ForwardLoom.Duel.finish,
    ForwardLoom.Duel.arrive,separate,ticks,lag]

theorem report : Outcome (start m n b) (signal m n) (Reaches (CTS.initial program (raw m n b))) := by
  rw [Duel.source]
  exact result m n b

theorem trial : Outcome (changed m n b) (lag m n) (m≠n ∨ b=false) := by
  rw [exchange,show (b=false)=((!b)=true) by cases b <;> simp]
  have h := result m n (!b)
  rw [time] at h
  constructor
  · intro e
    have a := h.1 e
    constructor
    · rw [opening,←run_add];exact a.1
    intro i l
    rw [opening,←run_add]
    exact a.2 _ (by omega)
  rintro e ⟨i,g⟩
  rw [opening,←run_add] at g
  exact h.2 e ⟨_,g⟩

theorem maxFactor : factor m n b≤wait (Duel.size m n) := by
  rw [supplied,←multiple m n b]
  have u := residue m n b
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem bound {i : Nat} (e : i≤deadline (Duel.size m n)) :
    stamp m n b i≤reserve (Duel.size m n) := by
  have v := Couple.bounded target (raw m n b) i (deadline (Duel.size m n)+3) (by omega)
  rw [Duel.length] at v
  change Couple.stamp target (raw m n b) i≤Duel.budget (Duel.size m n) at v
  have u := Nat.mul_le_mul v (maxFactor m n b)
  change (seed program).P*factor m n b*elapsed program (raw m n b) i≤_
  rw [Nat.mul_right_comm]
  exact u

theorem early {i : Nat} (e : i≤deadline (Duel.size m n)) :
    stamp m n b i+42≤signal m n := by
  have a := bound m n b e
  have d (N i : Nat) : reserve N≤distance N i := by unfold distance;omega
  have u := d (Duel.size m n) m
  have v := d (Duel.size m n) n
  rw [time,lag]
  split <;> omega

theorem chronology (u : m≠n) :
    ∃ i,Duel.index m n<i ∧ Mark (state program (raw m n false) i) ∧
      Couple.Path target (raw m n false) i ∧
      ticks (Duel.size m n)<stamp m n false i ∧ stamp m n false i+42≤signal m n := by
  obtain ⟨i,l,e,p⟩ := Duel.firstWithin m n false ((Duel.source ..).mpr (.inl u))
  have g : Duel.index m n<i := by
    rcases Nat.lt_trichotomy i (Duel.index m n) with a|a|a
    · exact False.elim ((Duel.prior m n false i a).2 e)
    · rw [a] at e
      cases (Duel.sampled m n false).mp e
    exact a
  refine ⟨i,g,e,p,?_,early m n false (Nat.le_of_lt l)⟩
  rw [←schedule m n false]
  exact Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded m n false) rfl p.live g)
    (clock m n false).positive

end Rule30.SparseTag.Sync
