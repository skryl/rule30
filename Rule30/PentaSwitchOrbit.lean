import Rule30.PentaSwitchRanks

/-! The observer reads the mode at tick zero and knows the initial length.
For each command, recover its exact date, physical head and all
write masks, in chronological order. -/
namespace Rule30.Penta.Switch
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Film)
open Needle (Stamp)
set_option Elab.async false

def mode (A : Film) := !(A 0 227202)
def observer (A : Film) := Needle.walk (program (mode A)) (view A) 2

theorem initialMode (p b : Bool) : mode (run (row p b))=p := by
  rw [mode,run,pins,if_pos rfl,Bool.not_not]

theorem retainedMode (p b f : Bool) : mode (branch p b f)=p := by
  rw [mode,driven,Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.beforeEdit
    (by decide : 0<187)]
  exact initialMode p b

def calendar (p b : Bool) (k : Nat) := Needle.book (key p b false) k (tape p b k)
def maskDate (p b : Bool) (k : Nat) := Needle.due k (calendar p b (k+1)).extent

theorem startTape (p b : Bool) : Needle.Loaded (predicted p b false) (input b) := by
  intro i h
  change i<2 at h
  rcases i with _|_|i
  · exact masks p b false 0
  · exact masks p b false 1
  omega

theorem date (p b : Bool) (i : Fin 6) :
    observer (run (row p b)) i.val=calendar p b i.val := by
  have g := active p b i
  have h := Needle.dates (startTape p b) (p:=program p) (k:=i.val)
    (Needle.smaller (clock p b false) g.2) (Veil.earlier_live _ _ _ g.1)
  rw [observer,initialMode,original]
  refine h.trans ?_
  change Needle.book (predicted p b false 0) i.val (tape p b i.val)=_
  rw [calendar,Needle.book,Needle.book,Needle.pack_eq i.val _
    (M:=predicted p b false 0) (N:=key p b false)
    (fun j _ l => masks p b false ⟨j,Nat.lt_of_lt_of_le l g.2⟩)]

theorem physical (p b : Bool) (i : Fin 6) :
    view (run (row p b)) (calendar p b i.val).date i.val=(tape p b i.val).head?.getD false := by
  rw [←date p b i,observer,initialMode,original]
  have g := active p b i
  exact Needle.physical (startTape p b) (Needle.smaller (clock p b false) g.2) g.1

theorem order (p b : Bool) (i : Fin 5) :
    (calendar p b i.val).date<maskDate p b i.val ∧
    maskDate p b i.val<(calendar p b (i.val+1)).date := by
  have f := active p b ⟨i.val+1,by omega⟩
  have h := Needle.order (startTape p b) (p:=program p) (k:=i.val)
    (Needle.smaller (clock p b false) f.2) (active p b ⟨i.val,by omega⟩).1
  rw [maskDate,←date p b ⟨i.val,by omega⟩,←date p b ⟨i.val+1,by omega⟩,observer,initialMode,original]
  exact h

theorem receipt (p b : Bool) (i : Fin 5) (j : Nat) (l : j<(calendar p b (i.val+1)).extent) :
    view (run (row p b)) (maskDate p b i.val) j=key p b false j := by
  have h : (calendar p b (i.val+1)).extent≤6 := (active p b ⟨i.val+1,by omega⟩).2
  rw [original]
  exact (Needle.masks (k:=i.val) (Needle.smaller (clock p b false) h) j l).trans
    (masks p b false ⟨j,by omega⟩)

theorem firstDate (p b : Bool) : calendar p b 2=⟨4,72⟩ := by cases p <;> cases b <;> decide +kernel
theorem secondDate (p b : Bool) : calendar p b 5=⟨6,640⟩ := by cases p <;> cases b <;> decide +kernel

theorem onset (p b : Bool) (i : Fin 6) :
    ((calendar p b i.val).date<72 ↔ i.val<2) ∧ 2^i.val ∣ (calendar p b i.val).date :=
  (show ∀p b : Bool,∀i : Fin 6,
    ((calendar p b i.val).date<72 ↔ i.val<2) ∧ 2^i.val ∣ (calendar p b i.val).date
    by decide +kernel) p b i

theorem maskOnset (p b : Bool) (i : Fin 5) :
    maskDate p b i.val<72 ↔ i.val<2 :=
  (show ∀p b : Bool,∀i : Fin 5,maskDate p b i.val<72 ↔ i.val<2 by decide +kernel) p b i

end Rule30.Penta.Switch
