import Rule30.CompassGrowthCounterRacePairTag

/-!
On the longer terminating branch a high at 10 precedes the
empty marker by one tick. The alarm column follows two beats
after the physical queue empties.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Cancel (meet)
open Queue.Flare (bit)
open Stop (detector)

private def clip (t : Nat) (j : Int) :=
  (Four.sweep 1 (Cancel.packed true false) t).testBit ((j+36).toNat-t)

private theorem packedAt (i : Fin 72) :
    (Cancel.packed true false).testBit i.val=Cancel.port true false (↑i.val-36) := by
  decide +revert +kernel

private theorem short_strip (n t : Nat) (j : Int) (l : -36≤j-↑t) (r : j+↑t≤35) :
    run (board n (some false)) (meet n+t) j=clip t j := by
  have h := Cancel.untouched (Nat.le_refl n) (Nat.lt_succ_self n)
  rw [decide_eq_true rfl] at h
  have f : Switch.Strip (Cancel.cone true false) (-36) (Cancel.packed true false) := by
    intro i
    rw [Cancel.cone,show ((-36:Int)+↑i+36).toNat=i by omega]
  have e : run (Cancel.observed n (n+1) n) t j=run (Cancel.cone true false) t j := by
    apply light_cone
    intro k b d
    have c := packedAt ⟨(k+36).toNat,by omega⟩
    dsimp only at c
    rw [show (↑(k+36).toNat:Int)-36=k by omega] at c
    rw [h k (by omega) (by omega),Cancel.cone,c]
  rw [run_add]
  change run (Cancel.observed n (n+1) n) t j=_
  rw [clip,e,←f.after t,Ruler.frame]
  congr 1
  omega

def standby : Row := fun j => if j<6 then bit (12+39*9+j)
  else (14 : Nat).testBit (j-6).toNat

theorem standby_row (n : Nat) (j : Int) (h : j<15) :
    run (board n (some false)) (meet n+6) j=standby j := by
  by_cases e : j<0
  · have a : run (board n (some false)) (meet n+6) j=run ether (meet n+6) j := by
      rw [run_add,run_add]
      apply light_cone
      intro i l r
      change Cancel.observed n (n+1) n i=_
      rw [Cancel.bottom (Nat.le_succ n) (by omega),Cancel.target,Growth.replace,if_neg (by omega),
        Cancel.medium]
    rw [a,periodic,standby,if_pos (by omega)]
    apply Queue.Flare.same
    unfold meet Cancel.base
    omega
  rw [short_strip _ _ _ (by omega) (by omega)]
  have g := (by decide +kernel : ∀i : Fin 15,clip 6 i.val=standby i.val) ⟨j.toNat,by omega⟩
  dsimp only at g
  rwa [show (↑j.toNat:Int)=j by omega] at g

theorem alone (n : Nat) :
    let z := run (board n (some false)) (meet n+6)
    z 6=false ∧ z 7=true ∧ z 8=true ∧ z 9=true ∧ z 10=false ∧ z 11=false := by
  dsimp only
  repeat' rw [short_strip n _ _ (by decide) (by decide)]
  decide +kernel

theorem late_pins (n : Nat) :
    let z := board n (some false)
    run z (tap n 0) 8=false ∧ run z (tap n 0) 9=false ∧ run z (tap n 0) 10=true ∧
    run z (turn n) 8=true ∧ run z (turn n) 9=true ∧ run z (turn n+11) 8=false := by
  dsimp only
  rw [turn_eq,tap,Nat.add_zero,Nat.add_assoc]
  repeat' rw [short_strip n _ _ (by decide) (by decide)]
  decide +kernel

theorem after_write (n i : Nat) (h : i≤8) :
    let u := Center.Reverse.word (run (board n (some false)) (meet n+i)) 6 5
    u≠7 ∧ (u=28 ↔ i=8) := by
  have v : Center.Reverse.word (run (board n (some false)) (meet n+i)) 6 5=
      Center.Reverse.word (clip i) 6 5 :=
    Center.words_equal (fun _ h => short_strip n _ _ (by omega) (by omega))
  rw [v]
  exact (by decide +kernel : ∀j : Fin 9,let u := Center.Reverse.word (clip j.val) 6 5
    u≠7 ∧ (u=28 ↔ j.val=8)) ⟨i,by omega⟩

theorem late_clock (n t : Nat) (l : t≤18) :
    run (board n (some false)) (meet n+t) 4=clock (meet n+t) := by
  rw [short_strip _ _ _ (by omega) (by omega),clock,
    Queue.Flare.same (j:=133+39*↑t) (by unfold meet Cancel.base;omega)]
  exact (by decide +kernel : ∀u : Fin 19,clip u.val 4=bit (133+39*↑u.val)) ⟨t,by omega⟩

theorem late_sample (n t : Nat) (l : t≤12) :
    run (board n (some false)) (tap n 1+t) 4=sample t := by
  rw [show tap n 1+t=meet n+(18+t) by unfold tap;omega,
    short_strip _ _ _ (by omega) (by omega)]
  exact (by decide +kernel : ∀u : Fin 13,clip (18+u.val) 4=sample u.val) ⟨t,by omega⟩

theorem pair_read (n : Nat) (b : Bool) :
    let z := board n (some b)
    let w := run z (tap n 0)
    let x := run z (turn n)
    w 8=false ∧ w 9=false ∧ w 10=(!b) ∧
    x 8=true ∧ x 9=(!b) ∧ run z (turn n+11) 8=b := by
  cases b
  · exact late_pins n
  have a := marker n 0
  have p := positive n 0
  rw [Nat.mul_zero,Nat.add_zero] at p
  exact ⟨a.one,a.two,a.three,p.1,p.2,(positive n 1).1⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
