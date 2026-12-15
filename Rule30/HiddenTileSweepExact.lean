import Rule30.HiddenTileSweepSieve

/-! Every comparison has an independently recoverable report
window. If a shortfall can only be one, its report is a single
ordinary tick. No external clock is part of the detector. -/
namespace Rule30.HiddenTile.Sweep
open Curtain (detector time port Quiet)
open Restart (edge gap Bits Bar)
open Ruler (frame)

variable {x y : Row} {t k m : Nat} {w : Bits}

theorem Ready.window (a : Ready x k w m y) (q : Quiet y m) :
    (∃ t, t<delay k w.length m ∧ detector.fires (run x t)) ↔ w.count true<k := by
  constructor
  · rintro ⟨t,l,h⟩
    exact Nat.lt_of_not_ge fun e => a.hold e q l h
  intro l
  exact ⟨Curtain.arrival w,by unfold delay time Curtain.arrival;omega,a.high.hit l⟩

theorem Ready.single (a : Ready x k w m y) (q : Quiet y m) (hm : 108≤m)
    (h : w.count true+1=k) (ht : t<delay k w.length m) :
    detector.fires (run x t) ↔ t+170=time k w.length := by
  have l : w.count true<k := by omega
  have e : loss (k-w.count true)=34 := by unfold loss;omega
  have f : 34≤loss k := by unfold loss;omega
  let T := time k w.length
  have u : 170≤T := by unfold T time;omega
  have v : Curtain.arrival w+170=T := by unfold T time Curtain.arrival;omega
  have r := a.high.hit l
  constructor
  · intro bad
    have t0 : Curtain.arrival w≤t := Nat.le_of_not_gt (fun lt => a.high.early l lt bad)
    by_cases early : t<T-163
    · apply Classical.byContradiction
      intro later
      apply Curtain.noRepeat (d:=t-Curtain.arrival w) (by unfold T at *;omega) (by omega) r (y:=x)
      · rwa [Nat.add_sub_of_le t0]
      exact fun _ _ _ => rfl
    by_cases middle : t≤T
    · have z : ∀ i : Int, -170≤i → i<0 → coat m (loss k) y i=Restart.stripe i := by
        intro i lo _
        have g := (Restart.margins m).2
        rw [coat,if_neg (by unfold Sweep.lower;omega)]
      have g : ∀ i, i< -(↑T:Int) → x i=Restart.under Curtain.clockPair 0 T
          (coat m (loss k) y) i := by
        rw [←show (0:Int)-↑T= -↑T by omega]
        exact a.lower
      have b : T%17=0 := by unfold T time Curtain.budget;omega
      have c := reject b u z g (fun _ ht => common a.high (by rw [e];exact ht)) t
        (by omega) middle
      exact False.elim (c bad)
    by_cases endBefore : t<T+9*loss k
    · have j := a.safe 34 (by omega) (by omega)
      have bar : Bar x T (Sweep.lower m (loss k)) (-70) := by
        intro i lo hi
        rw [j _ (by omega),coat,if_neg (by omega)]
        rfl
      have z := bar.move (by decide) (t-T) (-168)
        (by unfold Sweep.lower edge gap;omega) (by decide)
      rw [Nat.add_sub_of_le (by omega : T≤t)] at z
      have g := (Curtain.fires _ _).mp bad 2 (by decide)
      rw [frame,show (-170:Int)-↑t+↑(2:Nat)+↑t= -168 by omega,z] at g
      exact False.elim (Bool.false_ne_true g.symm)
    let n := t-(T+9*loss k)
    rw [show t=T+9*loss k+n by unfold n;omega] at bad
    exact False.elim (a.reach.quiet q (n:=n) (by unfold delay at ht;unfold n T;omega) bad)
  intro g
  rwa [show t=Curtain.arrival w by unfold T at v;omega]

theorem Ready.exact (a : Ready x k w m y) (q : Quiet y m) (hm : 108≤m)
    (h : k≤w.count true+1) (ht : t<delay k w.length m) :
    detector.fires (run x t) ↔ w.count true<k ∧ t+170=time k w.length := by
  by_cases r : k≤w.count true
  · exact iff_of_false (a.hold r q ht) (fun z => Nat.not_lt_of_ge r z.1)
  rw [a.single q hm (by omega) ht,and_iff_right (by omega : w.count true<k)]

end Rule30.HiddenTile.Sweep
