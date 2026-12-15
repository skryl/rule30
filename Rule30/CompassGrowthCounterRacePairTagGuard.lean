import Rule30.CompassGrowthCounterRacePairTagResult

/-!
An unchanged spatial detector for the ordinary family and the
separate interventions. Two extra conditions exclude premature
reports after deletion of a pending symbol. The 101 alternative
detects its actual empty command.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Guard
open Cancel (meet)
open Queue.Flare (bit)
open Center.Reverse (word)

def small (z : Row) := z 2=true ∧ z 3=false ∧ z 4=true

def detect (z : Row) :=
  (word z 6 5=7 ∧ z (-1)=true) ∨ (word z 6 5=28 ∧ z 4=true) ∨ small z

def first (r : Nat → Row) (t : Nat) :=
  detect (r t) ∧ ∀i<t,¬detect (r i)

variable {n t : Nat} {z : Row} {k : Kind}

theorem clear (h : ¬vacant z) (g : ¬small z) : ¬detect z := by
  rintro (⟨a,_⟩|⟨a,_⟩|a)
  · exact h (.inl a)
  · exact h (.inr a)
  exact g a

theorem empty (h : ∀i,2≤i → i≤4 → z i=run ether t i) : ¬small z := by
  rw [small,h 2 (by decide) (by decide),h 3 (by decide) (by decide),
    h 4 (by decide) (by decide),periodic,periodic,periodic]
  let j := t%11
  have g : ∀u : Fin 11,¬(bit (14+39*↑u.val)=true ∧ bit (15+39*↑u.val)=false ∧
      bit (16+39*↑u.val)=true) := by decide +kernel
  rw [Queue.Flare.same (j:=14+39*↑j) (by unfold j;omega),
    Queue.Flare.same (j:=15+39*↑j) (i:=12+39*↑t+3) (by unfold j;omega),
    Queue.Flare.same (j:=16+39*↑j) (i:=12+39*↑t+4) (by unfold j;omega)]
  exact g ⟨j,by unfold j;omega⟩

theorem held {p : Nat} (h : Cancel.Held z p) (l : p<11) : ¬detect z := by
  apply clear (shielded h l)
  apply empty (t:=p)
  intro j a b
  rw [h.1 _ (by omega),periodic]
  apply Queue.Flare.same
  unfold Cancel.color
  omega

theorem before (k : Kind) (l : t≤meet n) : ¬small (run (board n k) t) := by
  have g := fields n k
  have e : t≤meet (west n k) := by unfold meet Cancel.base at *;omega
  have p : t≤meet (east n k) := by unfold meet Cancel.base at *;omega
  by_cases a : t+5≤meet (west n k)
  · apply empty (t:=t)
    intro j u h
    exact ahead (by unfold Cancel.right;omega) (by unfold head;unfold meet Cancel.base at p;omega)
  let d := meet (west n k)-t
  have q : d≤4 := by unfold d;omega
  have f (j : Int) (u : 2≤j) (h : j≤4) :
      run (board n k) t j=Cancel.cell d (9-↑d-j).toNat := by
    rw [board,Cancel.beneath e p (by omega)]
    have v := Cancel.trace (west n k) (t:=t) (d:=d) (by omega) (by unfold d;omega)
      (9-↑d-j).toNat (by omega)
    rwa [show (9:Int)-↑d-↑(9-↑d-j).toNat=j by omega] at v
  rw [small,f 2 (by decide) (by decide),f 3 (by decide) (by decide),
    f 4 (by decide) (by decide)]
  exact (by decide +kernel : ∀u : Fin 5,¬(Cancel.cell u.val (9-↑u.val-2:Int).toNat=true ∧
    Cancel.cell u.val (9-↑u.val-3:Int).toNat=false ∧
    Cancel.cell u.val (9-↑u.val-4:Int).toNat=true)) ⟨d,by omega⟩

theorem standby (n i : Nat) (l : i≤8) :
    ¬small (run (board n (some false)) (meet n+i)) := by
  apply empty (t:=meet n+i)
  intro j a b
  have u : run (board n (some false)) (meet n+i) j=run (Cancel.observed n n n) i j := by
    rw [run_add]
    apply light_cone
    intro m g v
    change Cancel.observed n (n+1) n m=Cancel.observed n n n m
    rw [Cancel.common (Nat.le_succ n) _ (by omega),Cancel.common (Nat.le_refl n) _ (by omega),
      Cancel.port,Cancel.port,if_neg (by omega : m≠13),if_neg (by omega : m≠13)]
  rw [u,(Cancel.caught n i).1 _ (by omega),periodic]
  apply Queue.Flare.same
  unfold Cancel.color meet Cancel.base
  omega

theorem cold (n : Nat) :
    first (run (board n (some false))) (turn n) := by
  refine ⟨.inr (.inl ⟨?_,?_⟩),?_⟩
  · rw [turn_eq];exact (after_write n 8 (by decide)).2.mpr rfl
  · rw [turn_eq,late_clock _ _ (by decide),clock,
      Queue.Flare.same (j:=16) (by unfold meet Cancel.base;omega)]
    decide
  intro i l
  apply clear ((long_exact n).2 i l)
  by_cases h : i≤meet n
  · exact before _ h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
  exact standby n u (by rw [turn_eq] at l;omega)

theorem short (n : Nat) :
    first (run (board n none)) (tap n 0) := by
  have u (s : Nat) (a : s≤tap n 0) (i : Int) (l : -1≤i) (r : i≤4) :
      run (board n none) s i=run ether s i := by
    exact ahead (by simp only [west,Cancel.right,meet,Cancel.base];unfold tap meet Cancel.base at a;omega)
      (by simp only [east,head];unfold tap meet Cancel.base at a;omega)
  refine ⟨.inl ⟨short_mark n,?_⟩,?_⟩
  · rw [u _ (by omega) _ (by decide) (by decide),periodic,
      Queue.Flare.same (j:=115) (by unfold tap meet Cancel.base;omega)]
    decide
  intro i l
  exact clear ((short_exact n).2 i l) (empty (t:=i)
    (fun _ h g => u _ (by omega) _ (by omega) g))

theorem live (n t : Nat) : ¬detect (run (seed n (some true)) t) := by
  by_cases e : t≤meet n
  · apply clear (never_vacant n t)
    rw [seed,if_pos rfl,small,low_wire e (by decide),low_wire e (by decide),low_wire e (by decide)]
    exact before _ e
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge e)
  rw [seed,if_pos rfl,run_add]
  exact held (joined n i) (by omega)

end Guard

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
