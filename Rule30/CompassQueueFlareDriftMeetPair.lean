import Rule30.CompassQueueFlareDriftMeetWord

/-! Four bits suffice to follow the incoming front to the moving key. Check each transition against both possible next input cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t : Nat}

open Center.Reverse (word)

def mask (i : Nat) : Nat :=
  [0x1,0x101,0x202,0x4404,0x4040,0x404,0x1010,0x8080,0x2,0x404,0x4040,
   0x404,0x4040,0x404,0x2020,0x2020,0x100,0x1000,0x8000,0x2,0x10].getD i 0

theorem gate : ∀i : Fin 20, Valid (Flare.phase i.val) (decide (i.val%2=1)) 4
    (mask i.val) (mask (i.val+1)) := by decide +kernel

theorem incoming (h : Contact x false) (l : t≤20) :
    Band (run x t) (center 9 t) (Flare.phase t) 4 (mask t) := by
  induction t with
  | zero =>
    rw [run]
    exact ⟨h.1,by rw [show center 9 0=9 by decide,h.2];decide⟩
  | succ t ih =>
    have z := (ih (by omega)).next (gate ⟨t,by omega⟩)
    dsimp only at z
    have a : back (decide (t%2=1))=↑((t+1)/2)-↑(t/2) := by
      unfold back
      split <;> simp_all only [decide_eq_true_eq] <;> omega
    rw [a,show center 9 t-(↑((t+1)/2)-↑(t/2))=center 9 (t+1) by unfold center;omega,
      show Flare.phase t+39-(↑((t+1)/2)-↑(t/2))=Flare.phase (t+1) by unfold Flare.phase;omega] at z
    exact z

theorem raw (a : Contact x false) :
    key (run x 19) (-1)=15 ∧ key (run x 20) 0=8 := by
  have l := incoming a (t:=19) (by decide)
  have r := incoming a (t:=20) (by decide)
  have c : word (run x 19) 0 4=1 :=
    (by decide +kernel : ∀z : Fin 16,(mask 19).testBit z.val=true → z.val=1)
      ⟨word (run x 19) 0 4,Center.Reverse.short (run x 19) 0 4⟩ l.2
  have d : word (run x 20) (-1) 4=4 :=
    (by decide +kernel : ∀z : Fin 16,(mask 20).testBit z.val=true → z.val=4)
      ⟨word (run x 20) (-1) 4,Center.Reverse.short (run x 20) (-1) 4⟩ r.2
  have g : run x 19 (-1+1)=true := by
    have z := Center.word_bit (run x 19) 0 (show 0<4 by decide)
    rw [c] at z
    exact z.symm.trans (by decide)
  have j : run x 20 0=false := by
    have z := Center.word_bit (run x 20) (-1) (show 1<4 by decide)
    rw [d] at z
    exact z.symm.trans (by decide)
  have k : run x 20 (0+1)=true := by
    have z := Center.word_bit (run x 20) (-1) (show 2<4 by decide)
    rw [d] at z
    exact z.symm.trans (by decide)
  rw [key,key,g,j,k,l.1 _ (by decide),l.1 _ (by decide),l.1 _ (by decide),
    r.1 _ (by decide),r.1 _ (by decide)]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
