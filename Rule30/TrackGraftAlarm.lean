import Rule30.TrackGraftTerminal

/-! One fixed 201-cell spatial word, at the same address for all
depths. This theorem covers every subsequent raw tick. The launch
argument rules out earlier ticks using the western preload. -/
namespace Rule30.TrackGraft
open TrackBrake (view digit Holds)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def beforeWord :=
  0x95f06727d27a5cb3d8000800000000000000000000000000000000000000000000046b71b3c5974337852f5a5475
def alarmWord := 0x175c8b828937ba2178f3898000426f41d701d4e2f5717ec6ab4

def recognizer (n : Nat) (l : 0<n) : Detector where
  start := -131
  pattern := List.ofFn (fun i : Fin n => alarmWord.testBit i.val)
  nonempty := by intro e;have := congrArg List.length e;rw [List.length_ofFn,List.length_nil] at this;omega

def alarm := recognizer 201 (by decide)

private theorem before : ∀ i : Fin 369,scene true (-215+↑i.val)=beforeWord.testBit i.val := by
  decide +kernel

private theorem after : ∀ i : Fin 201,
    (TrackBrake.iterate beforeWord 84 % 2^369).testBit (168+i.val)=alarmWord.testBit i.val := by
  decide +kernel

variable {x : Row} {b : Bool}

theorem alarm_iff : alarm.fires x ↔ ∀i : Fin 201,x (-131+↑i.val)=alarmWord.testBit i.val := by
  suffices ∀n : Nat,∀l : 0<n,(recognizer n l).fires x ↔
      ∀i : Fin n,x (-131+↑i.val)=alarmWord.testBit i.val from this _ _
  intro n l
  simp only [Detector.fires,recognizer,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [List.length_ofFn]

theorem ends_of_alarm (h : alarm.fires x) : x (-16)=true ∧ x 69=true :=
  by
    have a := alarm_iff.mp h ⟨115,by decide⟩
    have c := alarm_iff.mp h ⟨200,by decide⟩
    exact ⟨a.trans (by decide +kernel),c.trans (by decide +kernel)⟩

theorem ordered_guard (h : alarm.fires x) (i : Fin 11) : x (-121-↑i.val)=imprint i.val := by
  have a := alarm_iff.mp h ⟨10-i.val,by omega⟩
  have g : ∀r : Fin 11,alarmWord.testBit (10-r.val)=imprint r.val := by decide +kernel
  dsimp only at a
  rw [show (-121:Int)-↑i.val=-131+↑(10-i.val:Nat) by omega,a,g]

theorem Stage.report (h : Stage x true) : alarm.fires (run x 84) := by
  rw [alarm_iff]
  intro i
  have q : Holds (digit beforeWord) 369 beforeWord := fun _ _ => rfl
  have r (j : Int) (a : ↑(168+i.val:Nat)-2*↑(84:Nat)≤j) (u : j≤↑(168+i.val:Nat)) :
      x (-215+j)=digit beforeWord j := by
    have c := before ⟨j.toNat,by omega⟩
    dsimp only at c
    rw [h _ (by omega),digit,if_pos (by omega),←c,show ↑j.toNat=j by omega]
  rw [show run x 84 (-131+↑i.val)=view x 84 (-215+↑(168+i.val:Nat)) by
        rw [view];congr 1;omega,
      TrackBrake.cone r,(q.after 84).read _ (by omega),after i]

theorem Stage.early (h : Stage x b) (s : Nat) (l : s<84) : run x s (-16)=false := by
  have r (j : Int) (a : ↑s-2*↑s≤j) (u : j≤↑s) : x (-16+j)=digit 0 j := by
    rw [h.clear _ (by omega) (by omega)]
    simp [digit]
  have q : Holds (digit 0) 84 0 := fun _ _ => rfl
  have z (t : Nat) : TrackBrake.iterate 0 t=0 := by
    induction t with
    | zero => rfl
    | succ t ih => exact ih
  rw [show run x s (-16)=view x s (-16+↑s) by rw [view];congr 1;omega,
    TrackBrake.cone r,(q.after s).read _ l,z]
  simp

theorem Stage.exact (h : Stage x b) (s : Nat) :
    alarm.fires (run x s) ↔ s=84 ∧ b=true := by
  constructor
  · intro g
    have l : 84≤s := by
      apply Nat.le_of_not_gt
      intro u
      have a := (ends_of_alarm g).1
      rw [h.early s (by omega)] at a
      contradiction
    have r : s=84 := by
      apply Decidable.byContradiction
      intro u
      exact retired h.ready s (by omega) (ordered_guard g)
    subst s
    exact ⟨rfl,h.endpoints.2.symm.trans (ends_of_alarm g).2⟩
  rintro ⟨rfl,rfl⟩
  exact h.report

theorem Stage.interrupt (h : Stage x true) :
    x 87=true ∧ alarm.fires (run x 84) ∧ ¬alarm.fires (run (flip x 87) 84) := by
  refine ⟨h.lit,h.report,fun g => ?_⟩
  have l := (ends_of_alarm g).2
  rw [h.cancel] at l
  contradiction

end Rule30.TrackGraft
