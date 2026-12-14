import Rule30.CompassDuetFeedback

/-!
Every input X has an autonomous six-command comparison loop.
Both modes share the same event detector. The entire row,
including every high program setting, is recovered after every
event in either mode.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Ruler (frame)

theorem triad {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i : Nat) :
    let y := race b p x
    let t := date b p x i
    let z := frame y t
    let n := track b p x i
    let v := track b p x (i+1)
    i≤t ∧ (∀ d, returns y i d ↔ d=t) ∧ z=(device b).row n ∧
      Chime.decode 7 (Chime.radius (baseAt p x+2) (header b)+2*t) z=
        (Gray.state n,header b) ∧
      (∀ d, event z d=decide (d=(device b).span n v)) ∧
      frame z ((device b).span n v)=(device b).row v := by
  obtain ⟨u,e,g⟩ := onTrack h b i
  have f := runOrder h b i
  have r : Chime.radius (track b p x i) (header b)=
      Chime.radius (baseAt p x+2) (header b)+2*date b p x i := by
    have z := Nat.mul_le_mul_left 2048 g
    have t : (Chime.device (header b)).P=2048 := spacing b
    rw [Chime.radius,Chime.radius,Chime.tick,Chime.tick,t,date,Radix.Panel.span,spacing,
      Nat.mul_sub,show baseAt p x+2=track b p x 0 from rfl]
    omega
  dsimp only
  rw [e,←r]
  refine ⟨u,raceReturns h b i,rfl,Chime.read _ (header b) (Nat.le_refl _),?_,(device b).arrival f⟩
  intro d
  rw [event,detected];exact f.2 d

theorem decision {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (r : Nat) :
    let t := date false p x (6*r)
    let y := race b p x
    returns y (6*r) t ∧
      frame y t=(device b).row (baseAt p (x+2*r)+2) ∧
      Rule30.run y (t+14336) ((t:Int)+14318)=b := by
  have e : date false p x (6*r)=date b p x (6*r) := by
    cases b
    · rfl
    exact (common p x r (i:=0) (.inl rfl)).2
  have f : track b p x (6*r)=baseAt p (x+2*r)+2 := slotAt b p x r (i:=0) (by decide)
  have a := (onTrack h b (6*r)).2.1
  rw [←e,f] at a
  refine ⟨(raceReturns h b _ _).mpr e,a,?_⟩
  let t := date false p x (6*r)
  have u : frame (race b p x) (t+14336) (-18)=b := by
    rw [Ruler.add,a]
    exact (relay b (upper p (x+2*r))).2.2.2.1
  rw [frame,show (-18:Int)+↑(t+14336:Nat)=(t:Int)+14318 by omega] at u
  exact u

theorem preceding {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (r : Nat) :
    let t := date b p x (6*r+5)
    let y := race b p x
    let k := upper p (x+2*(r+1))
    frame y t=(device b).row (8*k+1) ∧
      frame y (t+118784) (-18)=true ∧ frame y (t+133120)=(device b).row (8*k+2) ∧
      date b p x (6*(r+1))=t+133120 ∧
      Rule30.run (after b k) 14336 14318=(!b) := by
  let k := upper p (x+2*(r+1))
  have v : k.testBit 0=false := (matched h (r+1)).1
  obtain ⟨_,_,a,z,e⟩ := output b v
  have f : track b p x (6*r+5)=8*k+1 := by
    rw [slotAt _ _ _ _ (by decide),order,baseAt,show x+2*r+2=x+2*(r+1) by omega]
  have g := (onTrack h b (6*r+5)).2.1
  rw [f] at g
  refine ⟨g,?_,?_,?_,(feedback b v).2.2.1⟩
  · rw [Ruler.add,g];exact a
  · rw [Ruler.add,g];exact z
  apply ((raceReturns h b (6*(r+1)) _).mp ?_).symm
  rw [show 6*(r+1)=6*r+5+1 by omega,returns]
  exact ⟨_,_,(raceReturns h b _ _).mpr rfl,by rw [g,e,decide_eq_true rfl],rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Duet
