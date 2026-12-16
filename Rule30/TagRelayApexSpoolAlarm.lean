import Rule30.TagRelayApexSpool
import Rule30.TagRelayApexPeriod

/-! A single literal detector identifies precisely the empty visits.
The phase-5 test only requires the physical pin interface at each
arrival. Control tables, edits and future western data are arbitrary. -/
namespace Rule30.TagRelay.Apex.Pin
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Serial (Edits)
set_option Elab.async false

namespace Register
open Lamp (trace before test blank)
open Lamp.Imprint (implies history keep restart)

/-- For each variant of the diagnostic experiment the next handoff
still presents a valid driven phase. -/
def Installed (x : Row) (p : Edits → Nat → Nibble) :=
  ∀e n,∃f y, Ready (Serial.frame x e n) (drive f y) (p e n)

variable {x : Row} {p : Edits → Nat → Nibble} {t : Nat}

theorem silence (g : Installed x p) (e : Edits) (n : Nat) :
    blank (trace x e) (541959*n) := by
  obtain ⟨f,y,u⟩ := g e n
  have z : Beacon.Long.Frame Beacon.Long.count (Serial.frame x e n) 541959 (p e n) :=
    Beacon.Long.standard (r:=Cross.reader) (n:=43662) (y:=west f y)
      u (by decide) (by decide) (by decide) (by decide)
  intro j l a
  rw [before _ _ _ _ (by omega)]
  exact z.blank j l a

theorem slot (g : Installed x p) (e : Edits) (n : Nat) (dense : Bool) (l : t<541959) :
    test (trace x e) dense (541959*n+t) ↔ p e n=5 ∧ t=2109 := by
  obtain ⟨f,y,u⟩ := g e n
  apply Lamp.window (d:=395119) _ _ (by decide) (by decide) _ l
  · intro j h
    rw [before _ _ _ _ (by omega)]
    exact Beacon.hears (r:=Cross.reader) (n:=43662) (y:=west f y) u (by decide) h
  rw [←Nat.mul_succ]
  exact silence g e _

theorem marked (g : Installed x p) (e : Edits) (n : Nat) :
    Stamp.detector.fires (trace x e (541959*n)) ↔ p e n=5 := by
  obtain ⟨f,y,z⟩ := g e n
  rw [←Nat.add_zero (541959*n),before _ _ _ _ (by decide),run]
  constructor
  · intro m
    have u := Stamp.forces m (t:=2115) (by decide)
    rw [Beacon.hears (r:=Cross.reader) (n:=43662) (y:=west f y)
      z (by decide) (by decide)] at u
    by_cases h : p e n=5
    · exact h
    rw [Fixed.tone,if_neg (by simp [h])] at u
    exact False.elim ((by decide +kernel : Fixed.baseline 2115≠Fixed.tone 5 2115) u)
  intro h
  rw [h] at z
  exact Stamp.present (r:=Cross.reader) (n:=43662) (y:=west f y) z (by decide)

theorem detect (g : Installed x p) (e : Edits) (t : Nat) :
    Stamp.detector.fires (trace x e t) ↔ ∃n,t=541959*n ∧ p e n=5 := by
  constructor
  · intro m
    have v := implies (r:=trace x (keep e t)) (t:=t) (by rw [history];exact m)
      (by intro j;rw [restart,history])
    let n := (t+2109)/541959
    let r := (t+2109)%541959
    have w : t+2109=541959*n+r := by unfold n r;omega
    have h := slot g (keep e t) n true (t:=r) (by unfold r;omega)
    have d : r=2109 := (h.mp (by rwa [←w])).2
    have a : t=541959*n := by omega
    exact ⟨n,a,(marked g e _).mp (by rwa [←a])⟩
  rintro ⟨n,rfl,a⟩
  exact (marked g e _).mpr a

end Register

namespace Spool
open HiddenTile.Ivy.Fifo (Word line)
variable {x : Row} {i : Nibble} {e : Edits}

theorem installed (g : Prepared x i) : Register.Installed x (state i) :=
  fun e n => ⟨_,_,powered g e n⟩

theorem alarm (g : Prepared x i) (l : Legal e) (t : Nat) :
    Stamp.detector.fires (Lamp.trace x e t) ↔ ∃n,t=541959*n ∧ word i e n=[] := by
  rw [Register.detect (installed g)]
  exact exists_congr fun n => and_congr_right fun _ => (sense_word _ _ (valid g.2 l n)).2.1

theorem unedited (g : Prepared x i) (t : Nat) :
    Stamp.detector.fires (run x t) ↔ ∃n,t=541959*n ∧ line source (tape 0 i) n=[] := by
  rw [←Lamp.raw,alarm g quiet]
  simp only [untouched g]

def encodeWord (w : Word) :=
  ((List.finRange 16).find? (fun j => used 0 j && (tape 0 j == w))).getD 5

theorem codeword (a : used 0 i=true) : encodeWord (tape 0 i)=i := by decide +revert +kernel

/-- A single periodic background supports every allowed initial word. -/
theorem encoding : ∃u : Encoding,∀j : Nibble,used 0 j=true → Prepared (u.row (tape 0 j)) j := by
  obtain ⟨u,h⟩ := repeating.encoding (by decide) encodeWord
  refine ⟨u,fun j l => ⟨?_,l⟩⟩
  have m := h (tape 0 j)
  rwa [codeword l] at m

theorem physical_encoding : ∃u : Encoding,∀j : Nibble,used 0 j=true →
    (∀n,tape (cursor n) (read (run (u.row (tape 0 j)) (541959*n)))=line source (tape 0 j) n) ∧
    (∀t,Stamp.detector.fires (run (u.row (tape 0 j)) t) ↔
      ∃n,t=541959*n ∧ line source (tape 0 j) n=[]) := by
  obtain ⟨u,h⟩ := encoding
  exact ⟨u,fun j l => ⟨observe (h j l),unedited (h j l)⟩⟩

end Spool
end Rule30.TagRelay.Apex.Pin
