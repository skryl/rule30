import Rule30.ForwardLoomForgeCode

/-! A single detector checks the complete orbit, with no requirement
to know whether the matching command will be in either pass. -/
namespace Rule30.ForwardLoom.Forge

def delay (n i : Nat) := if late n i then 67 else 9
def date (w : Word) (i : Nat) := period*(w.length+i)+delay w.length i

theorem rings_load (n i u : Nat) (b : Bool) :
    Rings (load n i b) u ↔
      u=delay n i ∧ b=true ∧ (i%2=0 ∨ n%2=1) := by
  rcases (show i%2=0 ∨ i%2=1 by omega) with hi|hi <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with hn|hn <;> cases b <;>
    simp [Rings,load,slot,delay,late,hi,hn,relay,block]

theorem addresses (w : Word) (j : Int) (u : Nat) :
    Rings (line w j) u ↔
      ∃i : Nat,j=↑w.length+↑i ∧ u=delay w.length i ∧ Target w i := by
  constructor
  · intro h
    by_cases q : j<↑w.length ∨ j≥2*↑w.length
    · rw [away _ _ q] at h
      simp [Rings] at h
    let i := (j-↑w.length).toNat
    have e : i<w.length := by unfold i;omega
    have g : j=↑w.length+↑i := by unfold i;omega
    rw [g,loaded _ _ e,rings_load] at h
    exact ⟨i,g,h.1,by rw [Target,List.getElem?_eq_getElem e,h.2.1];exact ⟨rfl,h.2.2⟩⟩
  rintro ⟨i,rfl,rfl,g,e⟩
  obtain ⟨l,b⟩ := List.getElem?_eq_some_iff.mp g
  rw [loaded _ _ l,rings_load]
  exact ⟨rfl,b,e⟩

theorem sound (w : Word) (t : Nat) :
    alarm.fires (run (board w) t) ↔ ∃i,t=date w i ∧ Target w i := by
  have z : atPort (run (board w) t) 0=run (board w) t := by
    funext i
    rw [atPort,show port 0+i=i by unfold port;omega]
  rw [←z,board,reports]
  constructor
  · rintro ⟨n,u,rfl,h⟩
    obtain ⟨i,q,rfl,b⟩ := (addresses w _ _).mp h
    exact ⟨i,by rw [date,show n=w.length+i by omega],b⟩
  rintro ⟨i,rfl,b⟩
  exact ⟨_,_,rfl,(addresses _ _ _).mpr ⟨i,by omega,rfl,b⟩⟩

theorem intrinsic (w : Word) :
    Halts CTS.next marked (start w) ↔ alarm.eventually (code.row w) := by
  rw [criterion,encoded,Detector.eventually]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,(sound _ _).mpr ⟨i,rfl,h⟩⟩
  rintro ⟨t,e⟩
  obtain ⟨i,_,h⟩ := (sound _ _).mp e
  exact ⟨i,h⟩

end Rule30.ForwardLoom.Forge
