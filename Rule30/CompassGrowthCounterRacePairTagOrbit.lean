import Rule30.CompassGrowthCounterRacePairTagWire

/-!
Three command phases per eleven ticks. The 010 prefix performs
no writes. In the suffix, the length flag is local. A live pair
has a second item, while a singleton will consume its own write.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Queue.Flare (bit)
open Cancel (meet)
open Stop (detector)

def loops (n : Nat) := 26*(n+1)
def stamp (i : Nat) := 11*i+9
def start (n j : Nat) := stamp (loops n+j)
def middle (z : Row) := if z 10 then !z 9 else !z 8
def second (z : Row) := z 10 || z 11

variable {z : Row} {t n i : Nat}

theorem start_eq (n j : Nat) : start n j=meet n+6+11*j := by
  unfold start stamp loops meet Cancel.base
  omega

theorem tap_eq (n j : Nat) : tap n j=start n j+1 := by
  rw [tap,start_eq]
  omega

theorem turn_start (n : Nat) : turn n=start n 0+2 := by
  rw [turn_eq,start_eq]

theorem kept (n t : Nat) : regular (switched n) t := by
  by_cases h : t≤meet n
  · intro l
    rw [low_wire h (by decide)]
    exact early _ h l
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
  intro _
  rw [run_add,(joined n u).1 _ (by decide),clock]
  apply Queue.Flare.same
  unfold Cancel.color meet Cancel.base
  omega

theorem no_flash (n t : Nat) : ¬flash (seed n (some true)) t := by
  rintro ⟨u,_,h⟩
  rw [seed,if_pos rfl] at h
  exact rhythm (kept n u) (kept n _) (kept n _) h

theorem no_hit (n : Nat) : ¬detector.eventually (seed n (some true)) := by
  rw [seed,if_pos rfl]
  rintro ⟨t,f⟩
  by_cases h : t≤meet n
  · rw [Stop.fires,Queue.Flare.lit,low_wire h (by decide),low_wire h (by decide),
      low_wire h (by decide),low_wire h (by decide)] at f
    exact (long_first n).2 t (by rw [turn_eq];omega) f
  exact Cancel.quiet (joined n) ⟨t-meet n,by rwa [←run_add,Nat.add_sub_of_le (by omega)]⟩

theorem earlier (k : Kind) (l : t≤meet n) {j : Int} (u : 7≤j) (h : j≤11) :
    run (seed n k) t j=run ether t j := by
  have a := fields n k
  rw [seed]
  split
  · exact ahead_wire (by unfold Cancel.right;omega)
      (by unfold head;unfold meet Cancel.base at l;omega)
  exact ahead (by unfold Cancel.right meet Cancel.base at *;omega)
    (by unfold head;unfold meet Cancel.base at l;omega)

theorem reads (k : Kind) (h : i<loops n) :
    let z := seed n k
    run z (stamp i) 8=false ∧ middle (run z (stamp i+1))=true ∧
    run z (stamp i+2) 8=false := by
  have d : stamp i+2≤meet n := by unfold stamp meet Cancel.base loops at *;omega
  dsimp only [middle]
  rw [earlier _ (by omega) (by decide) (by decide),earlier _ (by omega) (by decide) (by decide),
    earlier _ (by omega) (by decide) (by decide),earlier _ (by omega) (by decide) (by decide),
    earlier _ (by omega) (by decide) (by decide)]
  simp only [periodic,stamp]
  rw [Queue.Flare.same (j:=85) (by omega),Queue.Flare.same (i:=12+39*↑(11*i+9+1:Nat)+10)
    (j:=126) (by omega),Queue.Flare.same (i:=12+39*↑(11*i+9+1:Nat)+9) (j:=125) (by omega),
    Queue.Flare.same (i:=12+39*↑(11*i+9+2:Nat)+8) (j:=20) (by omega)]
  rw [if_pos (by decide : bit 126=true)]
  decide

theorem zero (n : Nat) : run (seed n none) (start n 0) 8=false := by
  rw [seed,if_neg (by decide),ahead (by
      simp only [west,Cancel.right,start_eq,meet,Cancel.base];omega)
    (by simp only [east,head,start_eq,meet,Cancel.base];omega),periodic,
    Queue.Flare.same (j:=85) (by unfold start stamp;omega)]
  decide

structure Loaded (z : Row) (b : Bool) : Prop where
  six : z 6=false
  seven : z 7=true
  head : z 8=true
  nine : z 9=true
  other : second z=b

theorem held_loaded (a : Cancel.Held z 9) : Loaded z true := by
  have u := a.2
  have f : ∀w : Fin 512,(Cancel.limit 9).testBit w.val=true →
      w.val.testBit 0=false ∧ w.val.testBit 1=true ∧ w.val.testBit 2=true ∧
      w.val.testBit 3=true ∧ (w.val.testBit 4 || w.val.testBit 5)=true := by decide +kernel
  have g := f ⟨Center.Reverse.word _ _ 9,Center.Reverse.short ..⟩ u
  dsimp only at g
  repeat' rw [Center.word_bit _ _ (by decide)] at g
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2⟩

theorem loaded (n j : Nat) :
    Loaded (run (seed n (some true)) (start n j)) true := by
  rw [seed,if_pos rfl,start_eq,Nat.add_assoc,run_add]
  have u := joined n (6+11*j)
  rw [show (3+(6+11*j))%11=9 by omega] at u
  exact held_loaded u

theorem first (n : Nat) (b : Bool) : Loaded (run (seed n (some b)) (start n 0)) b := by
  cases b
  · rw [seed,if_neg (by decide),start_eq,Nat.mul_zero,Nat.add_zero]
    obtain ⟨a,b,c,d,e,f⟩ := alone n
    exact ⟨a,b,c,d,by rw [second,e,f];decide⟩
  exact loaded ..

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
