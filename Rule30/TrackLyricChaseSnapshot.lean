import Rule30.TrackLyricChaseWave

/-! A purely spatial alternative to eleven-tick comparisons. The five
interior bits of the seven-cell exterior words identify the phase.
Thus every transition between two allowed snapshots advances that phase.
The detector itself has no clock input or stored phase. -/
namespace Rule30.TrackLyric.Chase
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)
open Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 1200000

def card (r : Nat) : Nat := [55,81,90,75,120,12,86,82,95,65,98][r%11]?.getD 0
def snapshot (x : Row) (t : Nat) : Nat := word (run x t) (-4) 7
def flash (x : Row) (t : Nat) := ∀r : Fin 11,snapshot x t≠card r.val

variable {x : Row} {t D : Nat} {b : Bool}

theorem pattern (h : ∀j : Int, -4≤j → j≤2 → run x t j=bit (38+j+39*↑t)) :
    snapshot x t=card t := by
  have e : ∀r : Fin 11,∀i : Fin 7,(card r.val).testBit i.val=
      bit (34+↑i.val+39*↑r.val) := by decide +kernel
  have small : card t<2^7 := by
    have s := (by decide +kernel : ∀r : Fin 11,card r.val<2^7) ⟨t%11,by omega⟩
    simpa [card] using s
  unfold snapshot
  rw [←Nat.mod_eq_of_lt small]
  apply Cut.packedWord
  intro i l
  have z := e ⟨t%11,by omega⟩ ⟨i,l⟩
  simp only [card,Nat.mod_mod] at z
  rw [card,h _ (by omega) (by omega),z]
  exact same (by omega)

theorem successor (h : snapshot x t=card D) (e : ¬flash x (t+1)) :
    snapshot x (t+1)=card (D+1) := by
  obtain ⟨r,w⟩ : ∃r : Fin 11, snapshot x (t+1)=card r.val := by
    exact Classical.byContradiction fun miss => e fun r w => miss ⟨r,w⟩
  have a : Has (run x t) (-4) 7 (card D) := by
    rw [←h]
    exact fun _ l => Center.word_bit _ _ l
  have p := Cut.packedWord (a.after 1 (m:=5) (by decide))
  have z : Has (run x (t+1)) (-4) 7 (card r.val) := by
    rw [←w]
    exact fun _ l => Center.word_bit _ _ l
  rw [←run_add,Cut.chip z (r:=1) (by decide) (by decide)] at p
  have test : ∀q r : Fin 11,(card r.val >>> 1)%2^5=evolve (card q.val) 1%2^5 →
      card r.val=card (q.val+1) := by decide +kernel
  have g := test ⟨D%11,by omega⟩ r
  simp only [card,Nat.mod_mod] at g p
  rw [w]
  exact (g p).trans (by unfold card;rw [show (D%11+1)%11=(D+1)%11 by omega])

theorem diagnose (h : monitor x t) : ∃k,t≤k ∧ k≤t+11 ∧ flash x k := by
  apply Classical.byContradiction
  intro miss
  have s : ∃r : Fin 11,snapshot x t=card r.val :=
    Classical.byContradiction fun no => miss ⟨t,by omega,by omega,fun r w => no ⟨r,w⟩⟩
  obtain ⟨r,w⟩ := s
  have agree (i : Nat) (l : i≤11) : snapshot x (t+i)=card (r.val+i) := by
    induction i with
    | zero => exact w
    | succ i ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc]
      exact successor (ih (by omega)) (fun f => miss ⟨_,by omega,by omega,f⟩)
  have z := agree 11 (by decide)
  rw [show card (r.val+11)=card r.val by simp [card],←w] at z
  have e (i : Nat) (l : i<7) : run x t (-4+↑i)=run x (t+11) (-4+↑i) := by
    rw [←Center.word_bit (run x t) (-4) l,←Center.word_bit (run x (t+11)) (-4) l]
    exact congrArg (fun v => Nat.testBit v i) z.symm
  rcases h with u|u
  · exact u (e 5 (by decide))
  exact u (e 6 (by decide))

/-- The spatial test has the same deadline and requires only one snapshot. -/
theorem flashes (h : Cut.PulseAt (run x (D+9)) (-4) b) (u : Nat) :
    ∃t,D+u≤t ∧ t≤D+u+u/2+52 ∧ flash x t := by
  obtain ⟨t,l,v,m⟩ := recurs h u
  obtain ⟨k,a,c,f⟩ := diagnose m
  exact ⟨k,by omega,by omega,f⟩

end Rule30.TrackLyric.Chase
