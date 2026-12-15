import Rule30.CompassBellBatchParse

/-!
A generated first mark at source step j is announced by the
fixed pair 01 at tick 100*j+1, with no earlier occurrence.
The simulation advances 100 ticks per source step. It keeps the
two histories aligned up to the first mark, without a decoder
for arbitrary intermediate CTS configurations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch

open Watched (alarm)
open Watched.Control (First)

theorem heard {xs : List Xor.Pair} {j : Nat} (p : Hit xs j) (h : Xor.Valid xs) :
    First (Xor.row xs) (100*j+1) := by
  obtain ⟨u,x,v,rfl,g,b,_,rfl⟩ := p
  exact Xor.first u v x g b h

theorem physical (xs : Inputs) :
    Reaches (source xs) ↔ alarm.eventually (board xs) := by
  rw [installed]
  rcases match_source xs with ⟨q,h⟩|⟨j,g,b⟩
  · exact iff_of_false h (Xor.silent _ q (ready xs))
  exact iff_of_true ⟨j,b.1⟩ ⟨_,(heard g (ready xs)).1⟩

theorem verdict (xs : Inputs) :
    alarm.eventually (board xs) ↔ ∃ p∈xs, weight p.1≠weight p.2 := by
  rw [installed,Xor.correct _ (ready xs),no_difference]
  constructor
  · intro h
    apply Classical.byContradiction
    intro b
    apply h
    intro u m
    obtain ⟨p,v,rfl⟩ := List.mem_map.mp m
    exact Classical.byContradiction (fun d => b ⟨p,v,d⟩)
  rintro ⟨p,m,b⟩ h
  exact b (h _ (List.mem_map.mpr ⟨p,m,rfl⟩))

theorem report {xs : Inputs} {j : Nat} (f : FirstMark (source xs) j) :
    (packet xs).length≤j ∧ First (board xs) (100*j+1) ∧ run (board xs) (100*j) 2=true := by
  refine ⟨Nat.le_of_not_gt (fun k => unmarked xs j k f.1),?_⟩
  rcases match_source xs with ⟨_,h⟩|⟨i,u,b⟩
  · exact (h ⟨j,f.1⟩).elim
  have e : i=j := by
    have l := Nat.le_of_not_gt (fun a => b.2 j a f.1)
    have r := Nat.le_of_not_gt (fun a => f.2 i a b.1)
    omega
  subst i
  rw [installed]
  refine ⟨heard u (ready xs),?_⟩
  have v := ready xs
  obtain ⟨l,x,r,h,g,d,_,p⟩ := u
  rw [h] at v ⊢
  rw [p,(Xor.output l r x g v).1]
  cases ha : x.a <;> cases hb : x.b <;> simp_all only [Bool.false_xor,
    Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true,ne_eq,not_true_eq_false]

theorem through {xs : Inputs} {i : Nat}
    (u : ∀ j<i, ¬Mark (At (source xs) j)) (t : Nat) (a : t≤100*i) :
    ¬alarm.fires (run (board xs) t) := by
  intro b
  rcases match_source xs with ⟨_,h⟩|⟨j,_,f⟩
  · exact h ((physical xs).mpr ⟨t,b⟩)
  have v := Nat.le_of_not_gt (fun z => u j z f.1)
  exact (report f).2.1.2 _ (by omega) b

theorem following (c : State) (i : Nat) : At c (i+1)=CTS.next (At c i) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih => exact ih _

def simulation : Simulation (@CTS.next Digits.program) Mark alarm where
  Rel c x := ∃ xs i, c=At (source xs) i ∧ x=run (board xs) (100*i) ∧
      ∀ j<i, ¬Mark (At (source xs) j)
  finish := by
    rintro _ _ ⟨xs,i,rfl,rfl,u⟩ a
    refine ⟨1,?_⟩
    rw [←run_add]
    exact (report (xs:=xs) (j:=i) ⟨a,u⟩).2.1.1
  advance := by
    rintro _ _ ⟨xs,i,rfl,rfl,u⟩ a
    have r : ∀ j<i+1, ¬Mark (At (source xs) j) := by
      intro j k
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k) with b|rfl
      · exact u _ b
      exact a
    refine ⟨100,by decide,⟨xs,i+1,(following _ _).symm,?_,r⟩,?_⟩
    · rw [←run_add,Nat.mul_succ]
    intro j k
    rw [←run_add]
    exact through r _ (by omega)

theorem initialized (xs : Inputs) : simulation.Rel (source xs) (board xs) :=
  ⟨xs,0,rfl,rfl,by intro j h;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch
