import Rule30.TrackSpoolSpindleRevisitByte

/-!
Every return leaves the low letter at the same eight frame positions
and updates the two upper pins. At any return, even after arbitrarily
many previous turns, a single-site intervention exchanges increment
and hold without changing any of the three data bits, or toggles the
top bit without changing the mode.
-/
namespace Rule30.TrackSpool.Spindle.Revisit.Byte
open Ruler (frame)
open HiddenTile (Strip)
open HiddenTile.Cascade (change set edit)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def Reading (x : Row) (j : Int) (v : Value) (c : Bool) :=
  paper x (j+2) 8=input (low v) ∧ x j=high v ∧ x (j+1)=middle v ∧ x (j+19)=c

variable {x y : Row} {j : Int} {t s : Nat} {v : Value} {c : Bool}

theorem Clock.same (g : Clock x j) (h : ∀r,j+22≤r → x r=y r) : Clock y j := by
  intro t i l
  rw [←Ruler.same h _ _ (by omega)]
  exact g t i l

theorem Clock.later (g : Clock x j) (l : t%17=0) : Clock (frame x t) j := by
  intro r
  rw [←Ruler.add,show tone r=tone (t+r) by unfold tone;rw [show (t+r)%17=r%17 by omega]]
  exact g _

theorem Clock.run (g : Clock x j) (z : Strip x j 22 s) (l : s<2^22) (t : Nat) :
    Strip (frame x t) j 22 (layer s t) := by
  induction t with
  | zero => rw [Ruler.origin,layer];exact z
  | succ t ih =>
    have u : Strip (frame x t) (j+22-↑(22:Nat)) 22 (layer s t) := by
      rw [show j+22-↑(22:Nat)=j by omega]
      exact ih
    have f : layer s t<2^22 := by
      cases t
      · exact l
      exact Nat.mod_lt _ (by decide)
    have r := HiddenTile.Pace.join u (g t) f
    rw [show j+22-↑(22:Nat)=j by omega] at r
    exact r.next.trim (by decide) rfl

theorem Live.page (g : Live x j v c) : X x (j+2) (low v) := by
  have z := (table v c).2.2.2.1
  intro i l
  rw [show j+2+↑i=j+↑(2+i:Nat) by omega,g.2 _ (by omega),←z,
    show 256=2^8 by rfl,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    Nat.testBit_shiftRight]

theorem Live.shows (g : Live x j v c) : Reading x j v c := by
  have u := g.2 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  exact ⟨g.page.literal,u.trans (table v c).2.1,
    (g.2 1 (by decide)).trans (table v c).2.2.1,
    (g.2 19 (by decide)).trans (table v c).2.2.2.2.1⟩

theorem Live.next (g : Live x j v c) : Live (frame x 544) j (add v c 1) c := by
  have u := g.1.run g.2 (table v c).1 544
  rw [(table v c).2.2.2.2.2] at u
  exact ⟨g.1.later (by decide),u⟩

theorem Live.turn (g : Live x j v c) (k : Nat) :
    Live (frame x (544*k)) j (add v c k) c := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin,show add v c 0=v from
      (by apply Fin.ext;simp [add,Nat.mod_eq_of_lt v.isLt])]
    exact g
  | succ k ih =>
    have e : add (add v c k) c 1=add v c (k+1) := by
      apply Fin.ext
      cases c <;> simp [add] <;> omega
    rw [Nat.mul_succ,Ruler.add,←e]
    exact ih.next

theorem forever (v : Value) (c : Bool) (k : Nat) :
    Reading (frame (board v c) (544*k)) 0 (add v c k) c :=
  ((start v c).turn k).shows

theorem Live.select (g : Live x j v c) (d : Bool) :
    let y := set x (j+19) d
    x (j+19)=c ∧ y (j+19)=d ∧ (∀i,i≠j+19 → y i=x i) ∧ Live y j v d := by
  have e : ∀v : Value,∀c d : Bool,change (seed v c) 19 d=seed v d := by decide +kernel
  have s := edit g.2 19 d
  rw [e] at s
  refine ⟨g.shows.2.2.2,if_pos rfl,fun _ l => if_neg l,?_,s⟩
  exact g.1.same fun _ h => (if_neg (by omega)).symm

theorem Live.toggleHigh (g : Live x j v c) :
    let y := set x j (!high v)
    x j=high v ∧ y j=(!high v) ∧ (∀i,i≠j → y i=x i) ∧ Live y j (add v true 4) c := by
  have e : ∀v : Value,∀c : Bool,change (seed v c) 0 (!high v)=seed (add v true 4) c := by
    decide +kernel
  have s := edit g.2 0 (!high v)
  rw [e,Int.natCast_zero,Int.add_zero] at s
  refine ⟨g.shows.2.1,if_pos rfl,fun _ l => if_neg l,?_,s⟩
  exact g.1.same fun _ h => (if_neg (by omega)).symm

end Rule30.TrackSpool.Spindle.Revisit.Byte
