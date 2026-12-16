import Rule30.TrackChimeSnapPhase

/-! At a live source command, every incoming pulse, not only the
first, has the same Sieve expiry, symbol and cyclic phase. An empty
source supplies the same terminal residue on every other pulse. -/
namespace Rule30.TrackChime.Snap
open HiddenTile.Ivy.Fifo (Word line cursor)
open Divider (Wire)
set_option Elab.async false
set_option maxHeartbeats 100000

variable (p : CTS.Program) (w : Word)

def Echo (i n : Nat) :=
  (∀u,(Sieve.lamp p w n u).expired=true ↔ u=seat p w i) ∧
  mode p (label p w n (seat p w i))=cursor p i ∧
  decode p (label p w n (seat p w i))=(line p w i).head?

theorem incident (i k : Nat) (h : line p w i=[] → k%2=0) :
    Echo p w i (date p w i+k*Divider.span p w i) := by
  obtain ⟨a,f,g⟩ := factor p w i k h
  have l : 2^rank p w i≤date p w i+k*Divider.span p w i := by
    rw [f]
    exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨fun u => Sieve.expired (u:=u) (Sieve.unit p w) f g,?_⟩
  rw [seat,counted p w _ _ l]
  exact fields p w i _

variable {p : CTS.Program} {w : Word} {i n : Nat} {f : Wire}

theorem recurring (g : Good p w i f) (live : line p w i≠[]) (a : f n=true) :
    Echo p w i n := by
  obtain ⟨k,equ⟩ := (g.2 n).mp a
  rw [equ]
  exact incident p w i k (fun r => (live r).elim)

theorem contact (p : CTS.Program) (w : Word) (i : Nat) :
    Echo p w i (date p w i) := by
  simpa using incident p w i 0 (fun _ => rfl)

theorem before (g : Good p w i f) {u : Nat} (l : u<seat p w i) (a : f n=true) :
    (Sieve.lamp p w n u).expired=false := by
  obtain ⟨k,equ⟩ := (g.2 n).mp a
  rw [equ]
  apply Bool.eq_false_iff.mpr
  by_cases e : line p w i=[]
  · have r : date p w i+k*Divider.span p w i=(1+k)*2^rank p w i := by
      simp [date,Divider.span,rank,e,Drum.tail,beginTime,pack,depth,Sieve.scale,Nat.add_mul]
    obtain ⟨j,m,h,t⟩ := Sieve.valuation (1+k) (by omega)
    rw [r,h,Nat.mul_comm _ (2^rank p w i),←Nat.mul_assoc,←Nat.pow_add]
    intro y
    have d := (Sieve.expired (j:=rank p w i+j) (u:=u) (a:=m) (n:=2^(rank p w i+j)*m) (Sieve.unit p w) rfl t).mp y
    by_cases z : j=0
    · rw [z,Nat.add_zero] at d
      exact (Nat.ne_of_lt l) d
    have k0 := Sieve.strict (Sieve.field p w) (show rank p w i<rank p w i+j by omega)
    unfold seat at l
    omega
  exact fun y => (Nat.ne_of_lt l) (((incident p w i k (fun r => (e r).elim)).1 _).mp y)

end Rule30.TrackChime.Snap
