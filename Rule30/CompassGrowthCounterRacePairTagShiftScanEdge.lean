import Rule30.CompassGrowthCounterRacePairTagShiftScanRead

/-!
The eastern packet differs from its periodic prefix within
five cells at every age. Locate this difference at command
time and convert its distance to the number of surviving pairs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan
open Queue.Flare (bit)
open Center.Reverse (word)

def edge (n t : Nat) := head (amount n)-↑(t/2)
def key (i : Nat) := if i%2=0 then 1 else 2
def left (n i : Nat) := 2*block n-(i+1)/4
def sample (n i : Nat) := run (dry n) (date i)

variable {n i t : Nat} {z : Row}

private theorem miss : ∀s : Fin 26,
    (mask s.val).testBit (word (fun j => bit (Queue.Flare.phase (18+s.val)+j)) 0 5)=false := by
  decide +kernel

theorem edge_difference (n t : Nat) :
    ∃j,edge n t≤j ∧ j<edge n t+5 ∧ run (dry n) t j≠run ether t j := by
  apply Classical.byContradiction
  intro h
  have f := (moving (amount n) t).2
  rw [show Queue.Flare.center (wireOrigin (amount n)) (18+t)=edge n t by
    unfold Queue.Flare.center wireOrigin Queue.Flare.site edge head;omega] at f
  have g : word (run (upper (amount n)) t) (edge n t) 5=
      word (fun j => bit (Queue.Flare.phase (18+t%26)+j)) 0 5 := by
    apply Center.words_equal
    intro j l
    have a : run (dry n) t (edge n t+↑j)=run ether t (edge n t+↑j) :=
      Classical.byContradiction (fun e => h ⟨_,by omega,by omega,e⟩)
    rw [show upper (amount n)=dry n by rfl,a,periodic,Int.zero_add]
    apply Queue.Flare.same
    have m : Queue.Flare.phase (18+t)%143=Queue.Flare.phase (18+t%26)%143 := by
      rw [Queue.Flare.modulo (18+t),Queue.Flare.modulo (18+t%26),
        show (18+t)%26=(18+t%26)%26 by omega]
    rw [Int.add_emod _ (↑j:Int) 143,←m,←Int.add_emod]
    rw [show 12+39*↑t+(edge n t+↑j)=Queue.Flare.phase (18+t)+↑j+143*((amount n:Int)-5)
      by unfold edge head Queue.Flare.phase;omega,Int.add_mul_emod_self_left]
  rw [g,miss ⟨t%26,by omega⟩] at f
  contradiction

theorem phase_at (i : Nat) : ref (key i)=run ether (date i) := by
  funext j
  rw [ref,key,periodic]
  apply Queue.Flare.same
  unfold date slot
  split <;> simp <;> omega

theorem size_at (l : i≤8*block n) (r : Nat)
    (a : edge n (date i)≤11+↑r) (b : 11+↑r<edge n (date i)+5) :
    mass (key i) r=left n i := by
  unfold edge date slot head amount at a b
  unfold mass key left
  unfold block at *
  split <;> simp <;> omega

theorem edge_bound (l : i<8*block n) : 11≤edge n (date i) := by
  unfold edge date slot head amount
  unfold block at l
  omega

theorem east_view (l : i≤8*block n) (p : pulse z=key i)
    (h : ∀j,11≤j → z j=sample n i j) :
    ∃r v,seek (east z) r=some v ∧ mass (pulse z) v=left n i := by
  have a (u : Nat) :
      east z u=(sample n i (11+↑u) != run ether (date i) (11+↑u)) := by
    rw [east,p,phase_at,h _ (by omega)]
  have m : ∃j,11≤j ∧ j<edge n (date i)+5 ∧
      sample n i j≠run ether (date i) j := by
    by_cases b : i=8*block n
    · subst i
      refine ⟨11,by decide,by unfold edge date slot head amount block;omega,?_⟩
      rw [sample,show date (8*block n)=finish (amount n) by unfold date slot finish amount block;omega,
        periodic,Queue.Flare.same (j:=88) (by unfold finish;omega)]
      have e := (packet (amount n)).2.2.2.2.2
      rw [dry,e];decide
    obtain ⟨j,d,e,f⟩ := edge_difference n (date i)
    exact ⟨j,Int.le_trans (edge_bound (by omega)) d,e,f⟩
  obtain ⟨j,b,c,d⟩ := m
  obtain ⟨u,rfl⟩ := Int.le.dest b
  have e : east z u=true := by rw [a];simp [d]
  obtain ⟨v,f,g,o⟩ := previous e
  refine ⟨u+1,v,o,?_⟩
  rw [p]
  apply size_at l v _ (by omega)
  apply Int.le_of_not_gt
  intro m
  have b : sample n i (11+↑v)=run ether (date i) (11+↑v) := before _ _ m
  rw [a,b] at g;simp at g

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
