import Rule30.ForwardLoomRejoinSignal

/-! The period-two rhythm is continuous across both interfaces. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam Watched.Control

theorem early (b : Bool) (w : Word) (j : Nat) (l : j<734) :
    beat (input b w) j=true := by
  let p := Recall.pre (Recall.wait 208) (rest w)
  change run (Recall.writer (lead b) p) (2*j+1) 0=true
  have g : Prefix (lead b) (!b) b.toNat := Recall.full _ _ _
  by_cases e : j<630
  · exact Recall.beat (Recall.even _) (Recall.valid g) _ _
      (by rw [Recall.size,length];omega)
  rw [show 2*j+1=20*(lead b).length+(2*j+1-20*(lead b).length) by rw [length];omega,
    run_add,(Recall.wrote g _).1.eq]
  exact Recall.sustain 208 _ (rest w) _ (by rw [length];omega)

theorem pulses (b : Bool) (w : Word) (j : Nat) (l : j<879) :
    beat (input b w) j=true := by
  by_cases e : j<734
  · exact early b w j e
  rw [beat,show 2*j+1=1468+(2*(j-734)+1) by omega,run_add,(before _ _).eq]
  exact high (admits _ _) _ _ (by rw [count];omega)

theorem resume (b : Bool) (w : Word) (j : Nat) :
    beat (input b w) (879+j)=beat (again b false w) j := by
  rw [beat,show 2*(879+j)+1=1758+(2*j+1) by omega,run_add,(handoff _ _).eq]
  rfl

variable {b : Bool} {w : Word} {i : Nat}

theorem missed (e : verdict b w=some i) : Missing (input b w) (879+(10*i+10)) := by
  have u := (later (b:=b) (flip:=false) (by simpa using e : verdict (b ^^ false) w=some i)).2.2
  refine ⟨(resume _ _ _).trans u.1,fun j l => ?_⟩
  by_cases h : j<879
  · exact pulses _ _ _ h
  rw [show j=879+(j-879) by omega,resume]
  exact u.2 _ (by omega)

theorem whole (e : verdict b w=none) (j : Nat) : beat (input b w) j=true := by
  by_cases h : j<879
  · exact pulses _ _ _ h
  rw [show j=879+(j-879) by omega,resume]
  exact (never (b:=b) (flip:=false) (by simpa using e : verdict (b ^^ false) w=none)).2 _

end Rule30.ForwardLoom.Rejoin
