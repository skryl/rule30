import Rule30.DoubleRelayBobbinTrackSoloFenceReefListen

/-! A literal periodic-exterior family. A single fixed finite-state listener permanently commits to the correct branch, on every three-bit input and finite sequence of maps. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Reply
open Script (Maps patch verdict)

def seed (fs : Maps) (a b c : Bool) := board fs (patch (launch fs) a b c)

theorem finite (fs : Maps) (a b c : Bool) (i : Int)
    (h : i≤(landing fs:Int)+1 ∨ launch fs+2<i) :
    seed fs a b c i=stock i := by
  rcases h with l|l
  · exact (installed fs _).common l
  rw [seed,east _ _ (by omega),patch,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem operands (fs : Maps) (a b c : Bool) :
    seed fs a b c (launch fs)=a ∧ seed fs a b c (launch fs+1)=b ∧
    seed fs a b c (launch fs+2)=c := by
  rw [seed,east _ _ (by omega),east _ _ (by omega),east _ _ (by omega)]
  simp [patch,show launch fs+1≠launch fs by omega,show launch fs+2≠launch fs by omega,
    show launch fs+2≠launch fs+1 by omega]

theorem live (fs : Maps) (a b c : Bool) :
    output fs (seed fs a b c)=verdict fs (gate a b c) := by
  obtain ⟨f,g,h⟩ := operands fs a b c
  rw [output,result,f,g,h]

theorem fixed (fs : Maps) (a b c : Bool) :
    First (seed fs a b c) (call fs) ∧
    run (seed fs a b c) (call fs+12) 0=verdict fs (gate a b c) :=
  ⟨(installed fs _).first,(installed fs _).read.trans (live fs a b c)⟩

/-- Both the row and listener take the same form for arbitrary maps.
This criterion does not supply any date or upper bound to the listener. -/
theorem correct (fs : Maps) (a b c y : Bool) :
    (∃k,listen (seed fs a b c) k=.done y) ↔ verdict fs (gate a b c)=y := by
  have good : Equipped fs (seed fs a b c) := installed _ _
  constructor
  · rintro ⟨k,e⟩
    rw [good.listen,live] at e
    exact e.2
  intro g
  exact ⟨_,(good.listen y (call fs+13)).mpr ⟨Nat.le_refl _,(live _ _ _ _).trans g⟩⟩

theorem cofinal (fs : Maps) (a b c y : Bool) (cut : Nat) :
    (∃k≥cut,listen (seed fs a b c) k=.done y) ↔ verdict fs (gate a b c)=y := by
  have good : Equipped fs (seed fs a b c) := installed _ _
  constructor
  · rintro ⟨k,_,v⟩
    exact (correct ..).mp ⟨k,v⟩
  intro g
  refine ⟨cut+call fs+13,by omega,(good.listen _ _).mpr ?_⟩
  exact ⟨by omega,(live _ _ _ _).trans g⟩

end Reply

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
