import Rule30.DoubleRelayBobbinTrackPulseLoopPins

/-! On the 18-tick station, the initial value remains observable
through two later writes. Only three site-two samples are necessary
when the third sampling date is chosen from the second bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
open Plan
set_option Elab.async false

def decode (v : Nat → Bool) : Bool × Bool × Bool :=
  let b := v 3
  let c := v 21
  let changed := if c then v 26 else !v 44
  (b ^^ changed,b,c)

variable {a : Bool} {x : Row}

theorem recover (h : Seed a x) (b c : Bool) :
    decode (fun t => branch x b c t 2)=(a,b,c) := by
  obtain ⟨u,v,_,_,r,s⟩ := readout h b c
  simp only [decode,u,v,r,s]
  cases a <;> cases b <;> cases c <;> rfl

theorem intact (h : Seed a x) (b c : Bool) (t : Nat) :
    first (branch x b c) t ↔ t%18=0 :=
  appointments (follows x b c) h.1 t

theorem delay (h : Seed a x) (b c : Bool) :
    let X := branch x b c
    date false X 0=(if b then 0 else 8) ∧
    date false X 1=(if !c || (a ^^ b) then 26 else 18) ∧
    date false X 2=(if c || (a == b) then 44 else 36) := by
  intro X
  obtain ⟨_,_,_,l,r,s⟩ := readout h b c
  change X 8 2=_ at l
  change X 26 2=_ at r
  change X 44 2=_ at s
  simp only [date,arrive,show (plan false).pair=true by rfl,
    show span false*0=0 by rfl,show span false*1=18 by rfl,show span false*2=36 by rfl,
    show 0+8=8 by rfl,show 18+8=26 by rfl,show 36+8=44 by rfl,l,r,s]
  cases a <;> cases b <;> cases c <;> decide

theorem unedited (h : Seed a x) : branch x a (!a)=run x := by
  obtain ⟨u,v,_⟩ := pins h a (!a)
  exact unchanged _ _ _ u v

theorem steps (h : Seed a x) :
    run x 2 3=a ∧ run x 20 3=(!a) ∧ run x 38 3=a ∧
    run x 3 2=a ∧ run x 21 2=(!a) ∧ run x 39 2=a := by
  have z := pins h a (!a)
  have y := readout h a (!a)
  rw [unedited h] at z y
  simp only [Bool.not_not] at z y
  exact ⟨z.1,z.2.1,z.2.2,y.1,y.2.1,y.2.2.1⟩

theorem completion (h : Seed a x) :
    date false (run x) 0=(if a then 0 else 8) ∧
    date false (run x) 1=(if a then 26 else 18) ∧
    date false (run x) 2=44 := by
  have z := delay h a (!a)
  rw [unedited h] at z
  cases a <;> exact z

theorem examplePair (a : Bool) :
    let x := input a
    x 4=a ∧ (∀t,first (run x) t ↔ t%18=0) ∧
    run x 2 3=a ∧ run x 20 3=(!a) ∧ run x 38 3=a ∧
    ∀b c,decode (fun t => branch x b c t 2)=(a,b,c) := by
  have h := ready a
  obtain ⟨u,v,w,_⟩ := steps h
  exact ⟨inputBit a,appointments (ordinary _ _) h.1,u,v,w,recover h⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
