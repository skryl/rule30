import Rule30.CompassGrowthCounterRacePairTagShiftScanIssue

/-!
The first raw row after the last pop has 000010011 at 6 through
14. Every earlier raw tick is dark, including the two ticks
immediately preceding the report. The word is also absent on
the entire shifted orbit, with or without an insertion at 11.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan
namespace Early
open Queue.Flare (bit)
open Center.Reverse (word)
open Guard (splice)

def alarm : Detector :=
  ⟨6,List.ofFn (fun i : Fin 9 => Nat.testBit 400 i.val),by decide⟩

def seen (z : Row) := word z 6 9=400
def endAt (n : Nat) := 286*amount n
def report (n : Nat) := 44*block n-9

def First (r : Nat → Row) (d : Nat) :=
  alarm.fires (r d) ∧ ∀u<d,¬alarm.fires (r u)

variable {n k t s j i : Nat} {z : Row}

theorem detects (z : Row) : alarm.fires z ↔ seen z := by
  have e (i : Nat) (l : i<9) :
      alarm.pattern.get ⟨i,by simp [alarm,l]⟩=Nat.testBit 400 i := by
    simp only [alarm,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases l : i<9
    · rw [Center.word_bit _ _ l,←e i l]
      exact h ⟨i,by simp [alarm,l]⟩
    rw [Nat.testBit_lt_two_pow (by
      exact Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _) (Nat.pow_le_pow_right
        (by decide : 0<2) (show 9≤i by omega))),
      Nat.testBit_lt_two_pow (by
        exact Nat.lt_of_lt_of_le (by decide : 400<2^9) (Nat.pow_le_pow_right
          (by decide : 0<2) (show 9≤i by omega)))]
  intro h j
  have l : j.val<9 := by simpa [alarm] using j.isLt
  rw [e j.val l,←show word z 6 9=400 from h,Center.word_bit _ _ l]
  rfl

theorem end_date (n : Nat) : 97+report n=endAt n := by
  unfold endAt amount report block;omega

theorem final_pair (n : Nat) : issue (4*block n-1)=endAt n := by
  unfold endAt amount issue slot block;omega

theorem tip (n : Nat) :
    run (dry n) (endAt n) 13=true ∧ run (dry n) (endAt n) 14=true := by
  have h := (moving (amount n) (endAt n)).2
  rw [show endAt n%26=0 by unfold endAt;omega,
    show Queue.Flare.center (wireOrigin (amount n)) (18+endAt n)=13 by
      unfold Queue.Flare.center wireOrigin Queue.Flare.site endAt;omega] at h
  have f := (by decide +kernel : ∀v : Fin 32,(mask 0).testBit v.val=true →
      v.val.testBit 0=true ∧ v.val.testBit 1=true)
    ⟨word _ _ 5,Center.Reverse.short ..⟩ h
  dsimp only at f
  repeat' rw [Center.word_bit _ _ (by decide)] at f
  exact f

theorem issue_base (l : i<4*block n) (q : Int) (h : q≤13) :
    run (dry n) (issue i) q=ether q := by
  by_cases g : q=13 ∧ i=4*block n-1
  · rw [g.1,g.2,final_pair,(tip n).1];decide
  rw [dry,before _ _ (by unfold issue slot head amount;unfold block at *;omega),periodic,ether]
  apply Queue.Flare.same
  unfold issue slot;omega

theorem hit (n : Nat) : alarm.fires (run (dry n) (endAt n)) := by
  have a (j : Nat) (l : j<9) :
      run (dry n) (endAt n) (6+↑j)=Nat.testBit 400 j := by
    by_cases b : j=8
    · rw [b];exact (tip n).2
    rw [←final_pair,issue_base (by unfold block;omega) _ (by omega)]
    exact (by decide +kernel : ∀i : Fin 8,ether (6+↑i.val)=Nat.testBit 400 i.val)
      ⟨j,by omega⟩
  intro i
  have b : i.val<9 := by simpa [alarm] using i.isLt
  simp only [alarm,List.get_eq_getElem,List.getElem_ofFn]
  exact a i b

theorem low_bits (a : alarm.fires z) : word z 6 6=16 := by
  have h := (detects _).mp a
  unfold seen at h
  have e : word z 6 6=word (fun q => Nat.testBit 400 q.toNat) 0 6 := by
    apply Center.words_equal
    intro j p
    rw [←h,Int.zero_add,show (↑j:Int).toNat=j by omega,Center.word_bit _ _ (by omega)]
  rw [e];decide

theorem silent (l : t<endAt n) : ¬alarm.fires (run (dry n) t) := by
  intro f
  have a := (detects _).mp f
  unfold seen at a
  have m (q : Int) (b : q<head (amount n)-↑(t/2)) :
      run (dry n) t q=bit (12+39*↑(t%11)+q) := by
    rw [dry,before _ _ b,periodic]
    apply Queue.Flare.same;omega
  unfold endAt at l
  have e := low_bits f
  have p : word (run (dry n) t) 6 6=word (fun q => bit (12+39*↑(t%11)+q)) 6 6 := by
    apply Center.words_equal
    intro j b
    exact m _ (by unfold head;omega)
  rw [p] at e
  have s := (by decide +kernel :
    ∀i : Fin 11,word (fun q => bit (12+39*↑i.val+q)) 6 6=16 → i.val=0 ∨ i.val=3)
    ⟨t%11,by omega⟩ e
  dsimp only at s
  have u : word (run (dry n) t) 6 9=word (fun q => bit (12+39*↑(t%11)+q)) 6 9 := by
    apply Center.words_equal
    intro j b
    exact m _ (by unfold head;omega)
  rw [u] at a
  exact (by decide +kernel :
    ∀i : Fin 11,word (fun q => bit (12+39*↑i.val+q)) 6 9≠400) ⟨t%11,by omega⟩ a

theorem dark (a : Cancel.Held z s) (l : s<11) : ¬alarm.fires z := by
  intro f
  have h := a.2
  rw [show word z 6 9=400 from (detects _).mp f] at h
  exact (by decide +kernel : ∀i : Fin 11,(Cancel.limit i.val).testBit 400≠true) ⟨s,l⟩ h

theorem live (h : k≤n) (t : Nat) : ¬alarm.fires (run (wet n k) t) := by
  have g : k+1<amount n := by unfold amount;omega
  by_cases l : change (k+1)≤t
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [wet,run_add]
    exact dark (secure (armed g) _) (by omega)
  by_cases b : t+6≤change (k+1)
  · intro f
    apply silent (n:=n) (t:=t) (by unfold endAt;unfold change at l;omega)
    intro j
    rw [←f j]
    exact (above (k+1) (amount n) t (i:=6+↑j.val) (by unfold right;omega)).symm
  let d := change (k+1)-t
  have m : 0<d ∧ d<6 := by unfold d;omega
  have e : word (run (wet n k) t) 6 6=word (fun q => cell d (17-↑d-q).toNat) 6 6 := by
    apply Center.words_equal
    intro j a
    rw [wet,beneath g (by omega) (by omega)]
    have f := Race.trace (k+1) (t:=t) (d:=d) (by omega) (by unfold d;omega)
      ((17:Int)-↑d-(6+↑j)).toNat (by omega)
    rwa [show (17:Int)-↑d-↑((17:Int)-↑d-(6+↑j)).toNat=6+↑j by omega] at f
  intro f
  have a := low_bits f
  rw [e] at a
  exact (by decide +kernel : ∀i : Fin 6,0<i.val →
    word (fun q => cell i.val (17-↑i.val-q).toNat) 6 6≠16) ⟨d,m.2⟩ m.1 a

theorem unmarked (n : Nat) : First (run (board.row (finite n))) (report n) := by
  constructor
  · rw [prepared_dry,←run_add,end_date];exact hit n
  intro t l
  rw [prepared_dry,←run_add];exact silent (by rw [←end_date];omega)

theorem marked (h : k≤n) (t : Nat) : ¬alarm.fires (run (board.row (extra n k)) t) := by
  rw [prepared_wet h,←run_add];exact live h _

theorem handoff (h : k≤n) :
    (∀u,¬alarm.fires (add n (block k) (97+u))) ∧
    First (fun u => remove n k (97+u)) (report n) := by
  have e : issue (2*block k)≤endAt n := by unfold issue slot endAt amount block;omega
  refine ⟨?_,?_,?_⟩
  · intro t
    by_cases b : issue (2*block k)≤97+t
    · rw [(switch h b).1];exact live h _
    rw [add,splice,if_pos (by omega)]
    exact silent (by omega)
  · dsimp only
    rw [end_date,(switch h e).2];exact hit _
  intro t l
  dsimp only
  by_cases b : issue (2*block k)≤97+t
  · rw [(switch h b).2]
    exact silent (by rw [←end_date];omega)
  dsimp only [remove]
  rw [splice,if_pos (by omega)]
  exact live h _

end Early

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
