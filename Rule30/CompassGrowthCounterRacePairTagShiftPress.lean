import Rule30.CompassGrowthCounterRacePairTagShiftFifo

/-!
The unshifted run has a fresh opportunity to insert a pending
zero after each phase-0 write. This includes the very last
phase-0 write on an originally terminating queue. From that
change onward the single complemented site continues to give
the ordinary heads on the shifted tape forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
open Guard (splice)

def add (n j : Nat) := splice (run (dry n)) (issue (2*j)) (pressed n (2*j))
def remove (n k : Nat) :=
  let t := issue (2*block k)
  splice (run (wet n k)) t (Growth.replace (run (wet n k) t) 11 false)

variable {n k j a d : Nat} {z : Row}

theorem pending_plain (l : j<2*block n) :
    source (finite n) (4*j+2)=cfg 2 (full (2*block n-j)) := by
  let a := 2*block n-j-1
  rw [source,plus _ (4*j) 2]
  change after (after (cfg 0 (full (2*block n))) (4*j)) _=_
  rw [remain (by omega),show 2*block n-j=a+1 by unfold a;omega]
  change cfg 2 (full a++[true,false])=_
  rw [append]

theorem rotated (p : 0<a) (d : Nat) :
    let c := cfg 2 (turn a)
    (after c (2*d)).tape.head?=some false ∧
    (after c (2*d+1)).tape.head?=some true := by
  cases a with
  | zero => omega
  | succ a =>
    have h : after (cfg 0 (turn (a+1))) (2+2*d)=
        after (cfg 2 (turn (a+1))) (2*d) := by
      rw [plus _ 2 _,(loop a).1]
    have g : after (cfg 2 (turn (a+1))) (2*d)=cfg 0 (turn (a+1)) ∨
        after (cfg 2 (turn (a+1))) (2*d)=cfg 2 (turn (a+1)) := by
      rw [←h]
      by_cases e : d%2=1
      · left
        rw [show 2+2*d=4*(d/2+1) by omega,shifted (by omega)]
      right
      rw [show 2+2*d=4*(d/2)+2 by omega,plus,shifted (by omega),(loop a).1]
    dsimp only
    rw [next _ (2*d)]
    rcases g with g|g <;> rw [g] <;> exact ⟨rfl,rfl⟩

theorem add_after (n j : Nat) {t : Nat} (h : issue (2*j)≤t) :
    add n j t=run (pressed n (2*j)) (t-issue (2*j)) := by
  rw [add,splice,if_neg (by omega)]

theorem no_report (l : j<2*block n) (t : Nat) : ¬detector.fires (add n j t) := by
  by_cases e : t<issue (2*j)
  · rw [add,splice,if_pos e]
    exact (dry_first n).2 t (by unfold issue slot at *;omega)
  rw [add_after _ _ (by omega)]
  exact protected_dark (shut (n:=n) (i:=2*j) (by omega)).2 _

theorem continued (l : j<2*block n) (d : Nat) :
    let t := slot (2*j+1+d)
    let c := cfg 2 (turn (2*block n-j))
    (after c (2*d)).tape.head?=some (read (add n j t)) ∧
    (after c (2*d+1)).tape.head?=some (read (add n j (t+1))) := by
  let t := slot (2*j+1+d)
  have e : issue (2*j)≤t := by unfold issue t slot;omega
  have h := protected_reads (shut (i:=2*j) (n:=n) (by omega)).2
    (t:=t-issue (2*j)) (by unfold t issue slot;omega)
  obtain ⟨u,v⟩ := rotated (a:=2*block n-j) (by omega) d
  dsimp only
  rw [u,v,add_after _ _ e,add_after _ _ (show issue (2*j)≤t+1 by omega),
    show t+1-issue (2*j)=t-issue (2*j)+1 by omega,h.1,h.2]
  exact ⟨rfl,rfl⟩

theorem rescue (l : j<2*block n) :
    let t := issue (2*j)
    let u := run (dry n) t
    let v := add n j t
    source (finite n) (4*j+2)=cfg 2 (full (2*block n-j)) ∧
    u 11=false ∧ v 11=true ∧ (∀i,i≠11 → v i=u i) ∧
    (∀s,¬detector.fires (add n j s)) ∧
    ∀d,
      let c := cfg 2 (turn (2*block n-j))
      let r := slot (2*j+1+d)
      (after c (2*d)).tape.head?=some (read (add n j r)) ∧
      (after c (2*d+1)).tape.head?=some (read (add n j (r+1))) := by
  dsimp only
  rw [add_after _ _ (Nat.le_refl _),Nat.sub_self,run]
  exact ⟨pending_plain l,(shut (by omega : 2*j+2≤4*block n)).1,by rw [pressed,Growth.replace,if_pos rfl],
    fun _ e => by rw [pressed,Growth.replace,if_neg e],no_report l,continued l⟩

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
