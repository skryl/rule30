import Rule30.CompassGrowthCounterRacePairTagShiftColumnRead

/-!
At site 8 the dying trajectory follows its period-eleven word
through the nominal empty command and two further ticks.
The next four samples are all high. Every earlier eleven-sample
window identifies the correct pair command or idle position.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column
open Center.Reverse (word)

def finalWord (r : Nat) := if 12≤r then true else cyclic r
def lastStart (n : Nat) := Scan.Early.endAt n+5

variable {n t d : Nat} {f : Signal}

theorem event_bit (n : Nat) (l : d<6) :
    line (dry n) (Scan.Early.endAt n+(10+d))=finalWord (10+d) := by
  let t := Scan.Early.endAt n+(10+d)
  let c : Int := 8-↑(d/2)
  have a := (moving (amount n) t).2
  rw [show t%26=10+d by unfold t Scan.Early.endAt;omega,
    show Queue.Flare.center (wireOrigin (amount n)) (18+t)=c by
      unfold Queue.Flare.center wireOrigin Queue.Flare.site t c Scan.Early.endAt;omega] at a
  have p := (by decide +kernel : ∀i : Fin 6,∀v : Fin 32,
      (mask (10+i.val)).testBit v.val=true →
        v.val.testBit (i.val/2)=finalWord (10+i.val))
    ⟨d,l⟩ ⟨word _ _ 5,Center.Reverse.short ..⟩ a
  dsimp only at p
  rw [Center.word_bit _ _ (by omega),show c+↑(d/2)=8 by unfold c;omega] at p
  exact p

theorem start_bit (l : t≤Scan.Early.endAt n+9) : line (dry n) t=cyclic t := by
  unfold line column dry cyclic
  rw [before _ _ (by unfold head;unfold Scan.Early.endAt at l;omega),periodic]
  apply Queue.Flare.same;omega

theorem final_bits (l : d≤15) : line (dry n) (Scan.Early.endAt n+d)=finalWord d := by
  by_cases b : d<10
  · rw [start_bit (by omega),finalWord,if_neg (by omega),cyclic,cyclic]
    apply Queue.Flare.same;unfold Scan.Early.endAt;omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  exact event_bit _ (by omega)

theorem dry_regular (l : t<lastStart n) : regular (line (dry n)) t := by
  by_cases b : t+10≤Scan.Early.endAt n+9
  · exact standard (fun _ h => start_bit (by omega))
  unfold lastStart at l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show Scan.Early.endAt n≤t by omega)
  apply match_at (g:=finalWord) (u:=i)
  · intro j h
    rw [Nat.add_assoc]
    exact final_bits (by omega)
  · unfold Scan.Early.endAt;omega
  exact (by unfold regular;decide +kernel : ∀p : Fin 5,regular finalWord p.val) ⟨i,by omega⟩

theorem end_window (n : Nat) : gate (line (dry n)) (lastStart n)=3 := by
  have e := agreement (f:=line (dry n)) (g:=finalWord) (t:=lastStart n) (u:=5)
    (fun j h => by rw [lastStart,Nat.add_assoc];exact final_bits (by omega))
  rw [e.1];decide +kernel

theorem dry_first (n : Nat) : first (line (dry n)) (lastStart n+7) := by
  refine ⟨(ringing _ _).mp (end_window n),?_⟩
  intro u h
  by_cases b : u<7
  · exact (dry_regular (n:=n) (t:=u) (by unfold lastStart Scan.Early.endAt amount;omega)).2
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  rw [Nat.add_comm]
  exact prior (dry_regular (by omega))

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
