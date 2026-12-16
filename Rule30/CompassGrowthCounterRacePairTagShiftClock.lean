import Rule30.CompassGrowthCounterRacePairTagShiftFeedback

/-!
Five simultaneous sites identify the two command openings.
The observer can classify a tick without its date, elapsed time,
input length or any prior state. The test is valid on every raw
tick in the prefix, the transition and the indefinite continuation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
open Queue.Flare (bit)
open Center.Reverse (word)
open Guard (splice)

def select (v : Nat) := if v=19 ∨ v=30 then 1 else if v=28 ∨ v=2 then 2 else 0
def pulse (z : Row) := select (word z 3 5)
def rhythm (t : Nat) := if t%11=9 then 1 else if t%11=10 then 2 else 0

variable {z : Row} {t s n k j : Nat}

theorem medium_pulse (t : Nat) : pulse (run ether t)=rhythm t := by
  have e : word (run ether t) 3 5=word (fun i => bit (12+39*↑(t%11)+i)) 3 5 := by
    apply Center.words_equal
    intro j _
    rw [periodic];apply Queue.Flare.same;omega
  rw [pulse,e]
  have f := (by decide +kernel :
    ∀i : Fin 11,pulse (fun r => bit (12+39*↑i.val+r))=rhythm i.val) ⟨t%11,by omega⟩
  dsimp only [rhythm] at f
  rw [Nat.mod_mod] at f
  exact f

theorem dry_pulse (l : t≤slot (4*block n)) : pulse (run (dry n) t)=rhythm t := by
  rw [last_slot] at l
  have e : word (run (dry n) t) 3 5=word (run ether t) 3 5 := by
    apply Center.words_equal
    intro j b
    exact before _ _ (by unfold head;unfold finish at l;omega)
  rw [pulse,e]
  exact medium_pulse t

private def top (s v : Nat) : Row :=
  fun j => if j<6 then bit (18+39*↑s+(j-6)) else v.testBit (j-6).toNat

private theorem tests (s : Nat) (l : s<11) :
    ∀v : Fin 512,(Queue.Flare.shield s).testBit v.val=true → pulse (top s v.val)=rhythm s := by
  rcases show s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10
    by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem protected_pulse (a : Beacon.Armed z 0) (t : Nat) : pulse (run z t)=rhythm t := by
  have h := a.live.protected a.held t
  have e : word (run z t) 3 5=word (top (t%11) (word (run z t) 6 9)) 3 5 := by
    apply Center.words_equal
    intro j b
    rw [top]
    split
    · rename_i l
      exact h.1 _ l
    rw [Center.word_bit _ _ (by omega),show (6:Int)+↑((3:Int)+↑j-6).toNat=3+↑j by omega]
  have p := tests (t%11) (by omega) ⟨word _ _ 9,Center.Reverse.short ..⟩ h.2
  dsimp only [rhythm] at p
  rw [Nat.mod_mod] at p
  rw [pulse,e]
  exact p

theorem wet_pulse (h : k≤n) (t : Nat) : pulse (run (wet n k) t)=rhythm t := by
  have g : k+1<amount n := by unfold amount;omega
  by_cases l : change (k+1)≤t
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [wet,run_add,protected_pulse (armed g),rhythm,rhythm,
      show (change (k+1)+j)%11=j%11 by unfold change;omega]
  by_cases b : t+9≤change (k+1)
  · have e : word (run (wet n k) t) 3 5=word (run (dry n) t) 3 5 :=
      Center.words_equal (fun _ _ => above _ _ _ (by unfold right;omega))
    rw [pulse,e]
    exact dry_pulse (by rw [last_slot];unfold finish;unfold change at l;omega)
  let d := change (k+1)-t
  have u : d≤8 := by unfold d;omega
  have e : word (run (wet n k) t) 3 5=word (fun j => cell d (17-↑d-j).toNat) 3 5 := by
    apply Center.words_equal
    intro j f
    rw [wet,beneath g (by omega) (by omega)]
    have q := Race.trace (k+1) (t:=t) (d:=d) (by omega) (by unfold d;omega)
      ((17:Int)-↑d-(3+↑j)).toNat (by omega)
    rwa [show (17:Int)-↑d-↑((17:Int)-↑d-(3+↑j)).toNat=3+↑j by omega] at q
  rw [pulse,e]
  have p := (by decide +kernel :
    ∀i : Fin 9,pulse (fun j => cell i.val (17-↑i.val-j).toNat)=rhythm (11-i.val)) ⟨d,by omega⟩
  dsimp only [rhythm] at p
  rw [rhythm,show t%11=(11-d)%11 by unfold d;unfold change at *;omega]
  exact p

theorem add_pulse (l : j<2*block n) (t : Nat) : pulse (add n j t)=rhythm t := by
  by_cases b : t<issue (2*j)
  · rw [add,splice,if_pos b]
    exact dry_pulse (by unfold issue slot at *;omega)
  rw [add_after _ _ (by omega),protected_pulse (shut (by omega : 2*j+2≤4*block n)).2,
    rhythm,rhythm,show (t-issue (2*j))%11=t%11 by unfold issue slot at *;omega]

theorem remove_pulse (h : k≤n) (l : t≤slot (4*block n)) :
    pulse (remove n k t)=rhythm t := by
  by_cases b : issue (2*block k)≤t
  · rw [(switch h b).2];exact dry_pulse l
  dsimp only [remove]
  rw [splice,if_pos (by omega)]
  exact wet_pulse h _

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
