import Rule30.CompassGrowthCounterRacePairTagFeedback
import Rule30.CompassGrowthCounterRacePairTagEdge

/-!
A five-site test exactly at exhaustion and two separate authentic
later reports. None of the three tests needs the command phase.
The five-site timing theorem covers every unedited input. The
one-site controls use the column and the four-cell detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Cancel (meet)
open Stop (detector)
open Center.Reverse (word)

def date (i : Nat) := stamp (i/3)+i%3

theorem never_vacant (n t : Nat) : ¬vacant (run (seed n (some true)) t) := by
  rw [seed,if_pos rfl]
  by_cases h : t<meet n
  · have e : word (run (switched n) t) 6 5=word (run (board n (some false)) t) 6 5 :=
      Center.words_equal (fun _ p => low_wire (Nat.le_of_lt h) (by omega))
    rw [vacant,e]
    exact open_side _ h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [run_add]
  exact shielded (joined n u) (by omega)

theorem dates (n : Nat) :
    date (3*loops n+1)=tap n 0 ∧ date (3*loops n+2)=turn n := by
  rw [tap_eq,turn_start]
  unfold date start stamp
  omega

theorem short (n : Nat) :
    let z := code.row (input n none)
    let t := date (3*loops n+1)
    emptyAt z t ∧ reports z (t+12) ∧ Queue.Flare.first z (t+16) := by
  rw [encoded,seed,if_neg (by decide),(dates n).1]
  have e : tap n 0+1=turn n := by rw [tap_eq,turn_start]
  exact ⟨short_exact n,by rw [show tap n 0+12=turn n+11 by omega];exact short_report n,
    by rw [show tap n 0+16=turn n+15 by omega];exact short_first n⟩

theorem late (n : Nat) :
    let z := code.row (input n (some false))
    let t := date (3*loops n+2)
    emptyAt z t ∧ reports z (t+22) ∧ Queue.Flare.first z (t+26) := by
  rw [encoded,seed,if_neg (by decide),(dates n).2]
  exact ⟨long_exact n,long_report n,long_first n⟩

theorem busy (n : Nat) :
    let z := code.row (input n (some true))
    (∀t,¬vacant (run z t)) ∧ (∀t,¬flash z t) ∧ ¬detector.eventually z := by
  rw [encoded]
  exact ⟨never_vacant n,no_flash n,no_hit n⟩

def beforeCommand (n : Nat) (k : Kind) (i : Nat) :=
  ∀j<i,¬CTS.halted (source n k j)

variable {n i : Nat} {k : Kind}

private theorem phase {c : State} (h : ¬CTS.halted c) :
    (CTS.next c).phase.val=(c.phase.val+1)%3 := by
  rw [CTS.next]
  split
  · contradiction
  rfl

private theorem pace {c : State} (h : c.phase.val=i%3) :
    date i+duration c=date (i+1) := by
  unfold date duration stamp
  split <;> omega

theorem timeline (h : beforeCommand n k i) :
    At (source n k i) (run (code.row (input n k)) (date i)) ∧
    (source n k i).phase.val=i%3 := by
  rw [encoded]
  induction i with
  | zero => exact ⟨begin_at n k,rfl⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (fun _ g => h _ (by omega))
    have e : ¬CTS.halted (source n k i) := h i (by omega)
    have f := (a.advance e).1
    have r : source n k (i+1)=CTS.next (source n k i) := next ..
    rw [←run_add,pace b] at f
    rw [r,phase e,b]
    exact ⟨f,by omega⟩

private theorem compare_time (h : beforeCommand n k i) {m : Nat}
    (d : CTS.halted (source n k m)) (a : beforeCommand n k m)
    (r : emptyAt (code.row (input n k)) (date m)) :
    let z := code.row (input n k)
    (vacant (run z (date i)) ↔ CTS.halted (source n k i)) ∧
      ∀t<date i,¬vacant (run z t) := by
  have e : i≤m := Nat.le_of_not_gt (fun l => h m l d)
  by_cases b : i=m
  · subst i
    exact ⟨iff_of_true r.1 d,r.2⟩
  have u : date i<date m := by unfold date stamp;omega
  exact ⟨iff_of_false (r.2 _ u) (a _ (by omega)),fun t l => r.2 _ (by omega)⟩

theorem exact_time (h : beforeCommand n k i) :
    let z := code.row (input n k)
    let c := source n k i
    At c (run z (date i)) ∧
    (¬CTS.halted c → c.tape.head?=some (read c (run z (date i)))) ∧
    (vacant (run z (date i)) ↔ CTS.halted c) ∧ ∀t<date i,¬vacant (run z t) := by
  have a := (timeline h).1
  refine ⟨a,a.head,?_⟩
  rcases k with _|(_|_)
  · exact compare_time h (consumed n).2.2.2 (earliest n).1 (short n).1
  · exact compare_time h (consumed n).2.2.1 (earliest n).2 (late n).1
  exact ⟨iff_of_false ((busy n).1 _) (fun p => no_hit n ((correct _ _).mp ⟨i,p⟩)),
    fun _ _ => (busy n).1 _⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
