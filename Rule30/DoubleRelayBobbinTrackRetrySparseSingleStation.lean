import Rule30.DoubleRelayBobbinTrackRetrySparseSingleBound

/-! Both absolute sampling dates come from the current register.
The first perturbed pair is processed with the unedited state, so
the one-site intervention laws still hold. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (p : CTS.Program) (g : Nat)

def appointments (t : Nat) :=
  (tick p g (3*address t+1),tick p g (3*address t+2))

theorem observes (C : Column) (t : Nat) :
    next p g C t=step p g t (C (appointments p g t).1,C (appointments p g t).2) := rfl

def report (C : Column) (t : Nat) := ∃n,
  t=(appointments p g (memory p g C n)).2 ∧ output p g C n=none

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => trace g X

theorem ordered (n : Nat) :
    let a := appointments p g (memory p g F n)
    let b := appointments p g (memory p g F (n+1))
    a.1<a.2 ∧ a.2<b.1 := by
  simp only [appointments,addressed]
  exact Sparse.ordered p g n

theorem correct (t : Nat) : report p g F t ↔ Sparse.report p g F t := by
  simp only [report,appointments,addressed,online,
    Sparse.report,date,read_raw]

theorem prior {n : Nat} {D : Column}
    (h : ∀t,t<tick p g (3*n+1) → D t=F t) :
    memory p g D n=memory p g F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have d := Sparse.ordered p g n
    have y := ih (fun t b => h _ (Nat.lt_trans b (Nat.lt_trans d.1 d.2)))
    rw [memory,memory,y,next,next,addressed,pair,pair,h _ d.2,h _ (Nat.lt_trans d.1 d.2)]

theorem immediate {n : Nat} {D : Column}
    (h : ∀t,t<tick p g (3*n+1) → D t=F t) :
    output p g D n=answer p g D n := by
  rw [output,prior p g w h,learned,next,exact,answer,Sparse.prior g p n h]
  dsimp only [turn]
  rw [(unpack p g w n).1,(unpack p g w n).2.1]

theorem flip_high {n d : Nat} (h : w.length<n) (l : d≤tick p g (3*n+1)) :
    let C := changed g X (tick p g (3*n+1)) d
    memory p g C n=memory p g F n ∧
      (output p g C n=some true ↔ (tape p w n).head?≠some true) := by
  intro C
  have y : ∀t,t<tick p g (3*n+1) → C t=F t := before g X _ d
  rw [immediate p g w y]
  exact ⟨prior p g w y,(Sparse.flip_high g d p n w h l).2⟩

theorem flip_low {n d : Nat} (h : w.length<n) (l : d≤date p g n) :
    let C := changed g X (date p g n) d
    memory p g C n=memory p g F n ∧ output p g C n=swap (tape p w n).head? := by
  intro C
  have y : ∀t,t<tick p g (3*n+1) → C t=F t :=
    fun t x => before g X _ d t (Nat.lt_trans x (Sparse.ordered p g n).1)
  rw [immediate p g w y]
  exact ⟨prior p g w y,(Sparse.flip_low g d p n w h l).2⟩

variable {m : Nat} (prog : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
local notation "U" => Fixed.encoding.row (Fixed.input prog z)

theorem stationary (cut : Nat) :
    (∃t,cut≤t ∧ report Fixed.source g (trace g U) t) ↔
      Halts (Two.step prog) (Two.stopped prog) z := by
  rw [←Sparse.stationary g prog z cut]
  exact exists_congr (fun t => and_congr_right' (correct Fixed.source g (Fixed.input prog z) t))

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
