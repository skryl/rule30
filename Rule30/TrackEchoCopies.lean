import Rule30.TrackEchoSource

namespace Rule30.TrackEcho
open DoubleRelay.Bobbin.Track hiding kind Kind
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.B75
open ForwardLoom.B75.Diagonal (scan stutter mode)
open TrackChime.Trio (State)
open TrackChime.Beat (Kind kind)
open TrackChime (next value adjust)
open TrackTriplet (stream arrival)
set_option Elab.async false

variable {P w : Word} {i j k d a b c n m : Nat} {H : Prop}
variable {u v : Nat → Bool} {p q : Nat → Nat}

open TrackLanding (Slot site target)
variable {keep : Nat → Slot → Prop} {x : Row}

/-- Include every retained high at its own target date. The relation
contains no canonical choice among the 143 copies. -/
def route (P w : Word) (keep : Nat → Slot → Prop) (i n : Nat) :=
  ∃s,keep i s ∧ run (TrackUniform.row P w) (TrackLanding.date P w i s)
    (site P w i s)=true ∧ target P w i s=Diagonal.date 0 n

def covers (P w : Word) (keep : Nat → Slot → Prop) :=
  ∀i,stream P w i=true → ∃s,keep i s

theorem signal (h : Latch.Emitter P w H) (i : Nat) (s : Slot) :
    run (TrackUniform.row P w) (TrackLanding.date P w i s) (site P w i s) =
      stream P w i := by
  rw [TrackLanding.physical h,TrackUniform.read h,TrackTriplet.valid h]

theorem copies (h : Latch.Emitter P w H) (l : covers P w keep)
    (a : ∀n,v n=true ↔ ∃i,route P w keep i n) :
    Copies (stream P w) (tone P w) v phase (route P w keep) := by
  constructor
  · intro i q
    obtain ⟨s,r⟩ := l i q
    refine ⟨target P w i s/1048576,s,r,(signal h i s).trans q,?_⟩
    have := TrackLanding.grid h i s
    unfold Diagonal.date
    omega
  · exact fun _ => (a _).mp
  · intro i n g
    have d := (a _).mpr ⟨i,g⟩
    obtain ⟨s,r,q,f⟩ := g
    rw [signal h] at q
    exact ⟨q,d,by rw [phase,←f,TrackLanding.phase h];rfl⟩
  rintro i j b c ⟨r,_,_,m⟩ ⟨s,_,_,n⟩ e
  have := TrackLanding.ordered h e r s
  unfold Diagonal.date at m n
  omega

/-- The supply contract requires no inserted highs, quiet slots
included. The detector may stop listening once it has latched. -/
def supplies (P w : Word) (keep : Nat → Slot → Prop) (x : Row) :=
  ∀m,Diagonal.enable x m=true →
    (Diagonal.data x m=true ↔ ∃i,route P w keep i m)

open TagRelay.Apex.Beacon.Long (test count)

theorem conditional (h : Latch.Emitter P w H) (l : covers P w keep)
    (g : Diagonal.Armed stutter x 0) (e : supplies P w keep x) (dense : Bool) :
    ((∃t,test count dense x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  classical
  let y (n : Nat) := decide (∃i,route P w keep i n)
  have a : Diagonal.agrees x y :=
    fun m b => Bool.eq_iff_iff.mpr ((e m b).trans decide_eq_true_iff.symm)
  have z := resolve h (copies (v:=y) h l (fun _ => decide_eq_true_iff))
  exact ⟨(Diagonal.detected g a dense).trans z,(Diagonal.repeats g a dense).trans z⟩

theorem script (program : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (l : covers Latch.Script.P (Latch.Script.word program s) keep)
    (g : Diagonal.Armed stutter x 0)
    (e : supplies Latch.Script.P (Latch.Script.word program s) keep x) (dense : Bool) :
    (∃t,test count dense x t) ↔ Halts (Two.step program) (Two.stopped program) s :=
  (conditional (Latch.Script.correct program s) l g e dense).1

end Rule30.TrackEcho
