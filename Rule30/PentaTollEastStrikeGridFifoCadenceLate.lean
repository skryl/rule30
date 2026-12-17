import Rule30.PentaTollEastStrikeGridFifoCadenceArchive

/-! Finite recordings beginning after arbitrary delay. The observer
here knows its starting tick. Its only other argument is the list of
recorded bits. The reconstruction proof also supports other physical
paths with the same two kinds of replay guarantees. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1300

def segment (f : Bits) (cut n : Nat) := clip (fun i => f (cut+i)) n

theorem segmentLength (f : Bits) (cut n : Nat) : (segment f cut n).length=n := clipLength _ _

theorem segmentAt (f : Bits) (cut n t : Nat) (a : cut≤t) (b : t<cut+n) :
    play (segment f cut n) (t-cut)=f t := by
  rw [segment,played _ _ _ (by omega)]
  simp only [Nat.add_sub_of_le a]

abbrev Lookup := Nat → Nat → Nat → Nat

structure Archive (f g : Bits) (look : Lookup) : Prop where
  low : ∀cut,∃i,cut≤6*i ∧ 6*i%7=3 ∧ f (6*i)=false
  read : ∀cut i t,6*i%7=3 → f (6*i)=false → cut<look cut i t ∧ f (look cut i t)=g t

namespace Archive

variable (look : Lookup)

def recover (cut i m : Nat) (w : Word) :=
  clip (fun t => play w (look cut i t-cut)) m

def trial (cut i m : Nat) (w : Word) :=
  decide (cut≤6*i ∧ 6*i<cut+w.length ∧ 6*i%7=3) &&
  (!play w (6*i-cut)) &&
  ((List.range m).all fun t => decide (look cut i t<cut+w.length)) &&
  report (recover look cut i m w)

def late (cut : Nat) (w : Word) :=
  (List.range (cut+w.length)).any fun i =>
    (List.range (w.length+1)).any fun m => trial look cut i m w

variable {look : Lookup} {f g : Bits} (h : Archive f g look)
include h

theorem restored (cut n i m : Nat) (r : 6*i%7=3) (l : f (6*i)=false)
    (b : ∀t,t<m → look cut i t<cut+n) :
    recover look cut i m (segment f cut n)=clip g m := by
  unfold recover clip
  congr 1
  funext t
  obtain ⟨a,e⟩ := h.read cut i t.val r l
  exact (segmentAt f cut n _ (Nat.le_of_lt a) (b _ t.isLt)).trans e

theorem witness (cut n : Nat) (t : late look cut (segment f cut n)=true) :
    ∃m,report (clip g m)=true := by
  simp only [late,List.any_eq_true,trial,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',List.all_eq_true,List.mem_range,segmentLength] at t
  obtain ⟨i,_,m,_,⟨⟨⟨a,b,r⟩,l⟩,d⟩,e⟩ := t
  rw [segmentAt _ _ _ _ a b] at l
  rw [restored h cut n i m r l d] at e
  exact ⟨m,e⟩

theorem eventually (cut : Nat) {m : Nat} (b : report (clip g m)=true) :
    ∃k,∀n,k≤n → late look cut (segment f cut n)=true := by
  obtain ⟨i,a,r,l⟩ := h.low cut
  obtain ⟨u,e⟩ := boundedList ((List.range m).map (look cut i))
  refine ⟨u+6*i+m+1,?_⟩
  intro n p
  have bound (t : Nat) (d : t<m) : look cut i t<cut+n := by
    have := e (look cut i t) (List.mem_map.mpr ⟨t,List.mem_range.mpr d,rfl⟩)
    omega
  simp only [late,List.any_eq_true,trial,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',List.all_eq_true,List.mem_range,segmentLength]
  exact ⟨i,by omega,m,by omega,⟨⟨⟨a,by omega,r⟩,
    (segmentAt _ _ _ _ a (by omega)).trans l⟩,bound⟩,
    by rw [restored h cut n i m r l bound,b]⟩

end Archive

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem copies : Archive (recording p s) (recording p s) fetch :=
  ⟨lateLow p s,fun cut i t _ => fetchedLate p s cut i t⟩

def late := Archive.late fetch

theorem lateSound (cut t : Nat) (b : late cut (segment (recording p s) cut t)=true) :
    Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨m,q⟩ := Archive.witness (copies p s) cut t b
  exact sound p s m q

theorem latePersistent (cut : Nat) (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃k,∀t,k≤t → late cut (segment (recording p s) cut t)=true := by
  obtain ⟨m,b⟩ := persistent p s h
  exact Archive.eventually (copies p s) cut (b m (Nat.le_refl _))

theorem lateDetects (cut : Nat) :
    (∃t,late cut (segment (recording p s) cut t)=true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨t,b⟩
    exact lateSound p s cut t b
  intro h
  obtain ⟨m,b⟩ := latePersistent p s cut h
  exact ⟨m,b m (Nat.le_refl _)⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
