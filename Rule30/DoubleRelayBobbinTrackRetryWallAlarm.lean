import Rule30.DoubleRelayBobbinTrackRetryWallRun

/-! A report is issued on the second sample, before the next hold.
Only the measured pairs influence the future schedule. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (p : CTS.Program)

def report (C : Column) (t : Nat) :=
  ∃k,t=second p (listen p C k) ∧ (step p (listen p C k) C).1=some none

theorem playback (Y : World) (t : Nat) :
    report p (stream p Y) t ↔ ∃k,t=second p (visit p Y k) ∧ result p Y k=some none := by
  simp only [report,replay,contact,result]

def agrees (Y Z : World) (k : Nat) :=
  let u := visit p Y k
  ray Z k (first p u)=ray Y k (first p u) ∧ ray Z k (second p u)=ray Y k (second p u)

theorem prior {Y Z : World} {k : Nat} (h : ∀i,i<k → agrees p Y Z i) :
    visit p Z k=visit p Y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a := ih (fun i l => h i (by omega))
    obtain ⟨x,y⟩ := h k (Nat.lt_succ_self _)
    rw [visit,visit,a,step,step,x,y]

theorem only_pairs {Y Z : World} (h : ∀i,agrees p Y Z i) (t : Nat) :
    site p Z t=site p Y t ∧ (report p (stream p Z) t ↔ report p (stream p Y) t) := by
  have eq (i : Nat) : visit p Z i=visit p Y i := prior p (fun j _ => h j)
  have b (i : Nat) : hold p Z i=hold p Y i := by rw [hold,hold,eq]
  have r (i : Nat) : result p Z i=result p Y i := by
    obtain ⟨x,y⟩ := h i
    rw [result,result,eq,step,step,x,y]
  have f (i : Nat) : lag p Z i=lag p Y i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [lag,lag,ih,b]
  simp only [site,f,playback,eq,r,and_self,iff_self]

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "C" => stream p (run X)
local notation "I" => CTS.initial p w
local notation "D" => Queue.Diagonal.date p

theorem genuine (t : Nat) : report p C t ↔
    ∃n,t=second p (visit p (run X) (D (3*n+2))) ∧
      CTS.halted (iterateSource CTS.next I n) := by
  rw [playback]
  constructor
  · rintro ⟨k,rfl,h⟩
    obtain ⟨n,rfl,e⟩ := (delivered p w k none).mp h
    exact ⟨n,rfl,List.head?_eq_none_iff.mp e.symm⟩
  rintro ⟨n,rfl,h⟩
  exact ⟨_,rfl,(delivered p w _ _).mpr ⟨n,rfl,(List.head?_eq_none_iff.mpr h).symm⟩⟩

theorem cofinal (cut : Nat) :
    (∃t,cut≤t ∧ report p C t) ↔ Halts CTS.next CTS.halted I := by
  constructor
  · rintro ⟨t,_,y⟩
    obtain ⟨n,_,h⟩ := (genuine p w t).mp y
    exact ⟨n,h⟩
  rintro ⟨m,h⟩
  let n := m+cut
  have z := remaining I h n
  rw [Nat.sub_eq_zero_of_le (by unfold n;omega)] at z
  have g : CTS.halted (iterateSource CTS.next I n) :=
    List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z)
  refine ⟨_,?_,(genuine p w _).mpr ⟨n,rfl,g⟩⟩
  have := (Queue.Diagonal.budget p (3*n+2)).1
  have := unbounded p (run X) (D (3*n+2))
  obtain ⟨a,b,_⟩ := between p (run X) (D (3*n+2))
  unfold n at *
  omega

variable {m : Nat} (prog : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
local notation "U" => Fixed.encoding.row (Fixed.input prog z)

theorem fixed (cut : Nat) :
    (∃t,cut≤t ∧ report Fixed.source (stream Fixed.source (run U)) t) ↔
      Halts (Two.step prog) (Two.stopped prog) z :=
  (cofinal Fixed.source (Fixed.input prog z) cut).trans (Fixed.correct prog z)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
