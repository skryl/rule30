import Rule30.CompassGrowthCounterRaceFeedbackEdit

/-!
At every hot second contact the raw control and zero bits are
individually causal for the first-hit time. The larger proof is
the unedited simulation, independent of these diagnostics.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Queue.Flare (lit)
open Center.Reverse (word short)
open Stop (detector)

def slice (j : Int) := if j<6 then cell true 11 (8-j).toNat else (10:Nat).testBit (j-6).toNat

variable {z : Row} {p y : Nat}

theorem Contact.high (g : Contact p y z) (a : send (phase y)=true) {j : Int}
    (l : -22≤j) (u : j≤9) : z j=slice j := by
  rw [slice]
  split
  · rename_i h
    have f := trace p y (t:=visit p y) (d:=11) (by decide) (by rfl) (8-j).toNat (by omega)
    rw [a,show (19:Int)-↑(11:Nat)-↑(8-j).toNat=j by omega] at f
    rw [g.1 _ h,f]
  have v := (by decide +kernel : ∀ w : Fin 512,(limit 6).testBit w.val=true →
      ∀ i : Fin 4,w.val.testBit i.val=(10:Nat).testBit i.val)
    ⟨word z 6 9,short ..⟩ g.2 ⟨(j-6).toNat,by omega⟩
  dsimp only at v
  rwa [Center.word_bit _ _ (by omega),show (6:Int)+↑(j-6).toNat=j by omega] at v

def reset (ctrl : Bool) (z : Row) := Growth.replace z (if ctrl then 4 else 5) false

private theorem anchor (ctrl : Bool) : Frame ctrl (reset ctrl slice) 0 := by
  cases ctrl <;> unfold Frame <;> decide +kernel

theorem Contact.edited (g : Contact p y z) (a : send (phase y)=true) (ctrl : Bool) :
    Frame ctrl (reset ctrl z) 0 := by
  apply (show Frame ctrl (reset ctrl slice) 0 → _ from ?_) (anchor ctrl)
  intro h
  have e : word (reset ctrl z) (-22+↑(0:Nat)) (32-0)=
      word (reset ctrl slice) (-22+↑(0:Nat)) (32-0) := by
    apply Center.words_equal
    intro j l
    rw [reset,reset,Growth.replace,Growth.replace,g.high a (by omega) (by omega)]
  rw [Frame,e];exact h

theorem Contact.intervene (g : Contact p y z) (a : send (phase y)=true) :
    Queue.Flare.first z 20 ∧ Queue.Flare.first (Growth.replace z 4 false) 17 ∧
    ∀ t≤20,¬detector.fires (run (Growth.replace z 5 false) t) := by
  have f := (g.edited a true)
  have h := (g.edited a false)
  change Frame true (Growth.replace z 4 false) 0 at f
  change Frame false (Growth.replace z 5 false) 0 at h
  refine ⟨g.hot a,⟨(f.hits (by decide)).mpr (by decide),?_⟩,?_⟩
  · intro t l
    rw [f.hits (by omega)]
    omega
  intro t l
  rw [Stop.fires,h.hits l]
  simp

theorem causal (p y : Nat) (a : send (phase y)=true) :
    let z := sample p y y
    z 4=true ∧ z 5=true ∧ Queue.Flare.first z 20 ∧
      Queue.Flare.first (Growth.replace z 4 false) 17 ∧
      ∀ t≤20,¬detector.fires (run (Growth.replace z 5 false) t) := by
  have f := contactPins p y (Nat.le_refl y)
  exact ⟨by rw [f.1,a];simp,by rw [f.2.1];simp,(atProbe p y).intervene a⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
