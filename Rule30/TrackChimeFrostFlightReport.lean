import Rule30.TrackChimeFrostFlightCommands

/-! The same auxiliary crossing can be driven by the actual failed
header hop eight ticks later and eight sites east. All auxiliary
state and every alarm trial are identical. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

theorem drive (n j : Nat) :
    Slate.advance (box p w j n) (msg p w j n) (!echo (row p w) n j 8)=
      (box p w j (n+1),msg p w (j+1) n,fire p w j n) := by
  cases h : on p w n j with
  | true => rw [samples _ _ _ _ _ h (by decide),decide_eq_true rfl,Bool.true_xor,Bool.not_not,state]
  | false =>
    have e := active p w j n
    rw [h] at e
    have f := state p w j n
    rw [←masked,e,Bool.false_and] at f
    rw [←masked,e,Bool.false_and,f]

theorem receiver (n i : Nat) :
    cross (bank p w n i) (mail p w n i) (!right (row p w) n (8+i)) (!left (row p w) n (8+i))=
      (bank p w (n+1) i,mail p w n (i+1)) := by
  rw [(readings _ _ _).2,(readings _ _ _).1]
  simp only [cross,bank,mail,drive,show 2*(i+1)=2*i+1+1 by omega]
  rfl

def Report (n j : Nat) :=
  let m := msg p w j n
  match m.1 with
  | none => false
  | some a => m.2 && !echo (row p w) n j 8 && (Snap.decode p a).isNone

theorem report (n j : Nat) : Report p w n j=fire p w j n := by
  have h := congrArg (fun v => v.2.2) (drive p w n j)
  simp only at h
  rw [←h,Report,Slate.advance]
  cases (msg p w j n).1 <;> rfl

theorem certified (n j : Nat) (h : Report p w n j=true) :
    fails (row p w) n j ∧ (∀d,d≤8 → echo (row p w) n j d=decide (d<8)) ∧
      both (row p w) n (7+j/2) ∧ ∀k,8+j/2≤k → ¬both (row p w) n k := by
  rw [report] at h
  have a := actual _ _ _ _ h
  obtain ⟨r,b,q,e,z⟩ := (fired _ _ _ _).mp a
  subst j
  have g := launched _ _ _ _ _ e
  exact ⟨(stop _ _ _ _ g).mpr a,fun d l => contact _ _ _ _ _ a l,
    (physical _ _ _ _ g).mpr ((runTo _ _ _ _ _ e z _).mpr (by omega : 2*(addr p w r/2)≤addr p w r)),
    fun _ l => failure _ _ _ _ _ _ e z l⟩

theorem alarms (n : Nat) :
    (∃j,Report p w n j=true) ↔ listen p w (2*n)=true := by
  simp only [report,arrived]

theorem repeated (cut : Nat) :
    (∃n j,cut≤n ∧ Report p w n j=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨n,j,_,h⟩
    exact (Frost.result _ _).mp ⟨_,(alarms _ _ _).mp ⟨j,h⟩⟩
  intro h
  obtain ⟨t,l,v⟩ := (Frost.repeated p w (2*cut)).mpr h
  obtain ⟨n,j,e,_⟩ := required _ _ _ v
  rw [e] at v
  obtain ⟨k,y⟩ := (alarms _ _ _).mpr v
  exact ⟨n,k,by omega,y⟩

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem skipped (cut : Nat) :
    (∃u j,cut≤u ∧ Report Penta.Fixed.source (Penta.Fixed.input q s) u j=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (repeated Penta.Fixed.source (Penta.Fixed.input q s) cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Frost.Flight
