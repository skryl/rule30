import Rule30.CompassQueueFlarePortOuter
import Rule30.CompassQueueFlareRelay

/-! Every old armed contact contains a lower recurrent two-bit
entrance one or more spatial periods below it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
open Center.Reverse (word crop)

variable {x : Row} {a : Int} {n m j : Nat}

theorem restOfBase (h : Base x (a+9) 56) : Rest x a := by
  have f : Ready x a := readyOfBase (by
    intro i hi
    rw [h i (by omega)]
    congr 1
    omega)
  have g : word x a 9%256=120 := (crop x a 8).trans f.2
  have z : (word x a 9).testBit 8=false := by
    rw [Center.word_bit x a (by decide),h _ (by omega),
      show 56+(a+↑(8:Nat)-(a+9))=55 by omega]
    decide
  have e : ∀ i : Fin 512,i.val%256=120 → i.val.testBit 8=false → i.val=120 := by
    decide +kernel
  exact ⟨f.1,e ⟨word x a 9,Center.Reverse.short ..⟩ g z⟩

theorem lower (h : Armed x (site (link n (m+1)))) : Rest x (site n) := by
  apply restOfBase
  intro i hi
  rw [h.1 _ (by unfold site link at *;omega)]
  exact same (by unfold site link;omega)

theorem relay (h : Armed x (site (link n (m+1)))) :
    firstRequest x (site n) j ↔
      ∃ k,Flare.firstLow x (site (link n (m+1))) k ∧ j=k+26*(m+1) := by
  rw [←firstLow (lower h).ready]
  exact h.trace

theorem relayDouble (h : Armed x (site (link n (m+1)))) :
    firstDouble x (site n) j ↔
      ∃ k,Flare.firstLow x (site (link n (m+1))) k ∧ j=k+25+26*m := by
  rw [←(lower h).first,relay h]
  constructor
  · rintro ⟨k,v,e⟩
    exact ⟨k,v,by omega⟩
  rintro ⟨k,v,e⟩
  exact ⟨k,v,by omega⟩

theorem linked (h : Armed x (site (link n (m+1)))) :
    (∃ j,doubleLow x (site n) j) ↔ ∃ j,low x (site (link n (m+1))) j := by
  rw [←(lower h).exact,←h.heard]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
