import Rule30.PentaTollEastStrikeGridFifoCadenceRoute

/-! The two obligations left for a physical connection. Only the
first armed pickup matters. The wire may drop an arbitrary number
of the positive samples in the terminal forty-cycle. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Probe
open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 900

variable {P w : Word} {H : Prop} (a : Board P w)

def waiting (k : Nat) := ∀i,i<k → i%14=5 → pickup a.x i=false

structure Link : Prop where
  clean : ∀k,k%14=5 → waiting a k → pickup a.x k=true →
    ∃i,slot a i≤k ∧ sample a 8 i=true
  send : ∀j,∃n,let i := j+40*n
    waiting a (slot a i) → sample a 8 i=true → pickup a.x (slot a i)=true

theorem first (k : Nat) (g : k%14=5) (e : pickup a.x k=true) :
    ∃j,j≤k ∧ j%14=5 ∧ waiting a j ∧ pickup a.x j=true := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases n : waiting a k
    · exact ⟨k,Nat.le_refl _,g,n,e⟩
    apply Classical.byContradiction
    intro z
    apply n
    intro i h v
    apply Bool.eq_false_iff.mpr
    intro b
    obtain ⟨j,l,f⟩ := ih i h v b
    exact z ⟨j,by omega,f⟩

theorem bridge (h : Latch.Emitter P w H) (l : Link a) :
    (∃k,k%14=5 ∧ pickup a.x k=true) ↔ H := by
  constructor
  · rintro ⟨k,g,e⟩
    obtain ⟨j,_,v,b,r⟩ := first a k g e
    obtain ⟨i,_,q⟩ := l.clean j v b r
    exact (detect a h 0).mp ⟨i,Nat.zero_le _,q⟩
  intro yes
  obtain ⟨j,g⟩ := recurring a h yes
  obtain ⟨n,e⟩ := l.send j
  apply Classical.byContradiction
  intro z
  have b : waiting a (slot a (j+40*n)) :=
    fun i _ v => Bool.eq_false_iff.mpr (fun f => z ⟨i,v,f⟩)
  exact z ⟨_,armed a _,e b (g n)⟩

theorem stationary (h : Latch.Emitter P w H) (l : Link (board P w)) (cut : Nat) :
    (∃t,cut≤t ∧ Plate.alarm.fires (run (board P w).x t)) ↔ H :=
  (receiving P w cut).trans (bridge _ h l)

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def fixedBoard := board Latch.Fixed.P (Latch.Fixed.word p s)

theorem raw (cut : Nat) :
    (∃i,cut≤i ∧ sample (fixedBoard p s) 8 i=true) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  detect (fixedBoard p s) (Latch.Fixed.correct p s) cut

theorem fixed (l : Link (fixedBoard p s)) (cut : Nat) :
    (∃t,cut≤t ∧ Plate.alarm.fires (run (fixedBoard p s).x t)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  stationary (Latch.Fixed.correct p s) l cut

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Probe
