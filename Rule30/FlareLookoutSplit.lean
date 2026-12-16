import Rule30.FlareLookoutBand

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

variable {x : Row} {t : Nat}

theorem ready : Ready x ↔ Base x 103 141 ∧
    (word x 103 8=108 ∨ word x 103 8=172 ∨ word x 103 8=236) := by
  have e : ∀ i : Fin 512,(states 0).testBit i.val=true ↔
      (i.val%256=108 ∨ i.val%256=172 ∨ i.val%256=236) := by decide +kernel
  have q : word x 103 9%256=word x 103 8 := crop ..
  rw [Ready,Band,e ⟨_,short x 103 9⟩,q]

theorem quiet (h : Ready x) (l : t≤11) : ¬lit (run x t) :=
  (front h l).1.quiet (by decide) (by omega)

theorem nextBand (h : Ready x) : Band (run x 11) 103 141 9 (states 11) :=
  (front h (Nat.le_refl _)).phase (by decide)

theorem raw (x : Row) : fired x ↔ (word x 103 9).testBit 4=true := by
  rw [word_bit _ _ (by decide)]
  rfl

theorem reset (h : Ready x) (e : ¬fired (run x 11)) : Ready (run x 11) := by
  have z : ∀ i : Fin 512,(states 11).testBit i.val=true →
      ¬i.val.testBit 4=true → (states 0).testBit i.val=true := by decide +kernel
  rw [raw] at e
  exact ⟨(nextBand h).1,z ⟨word (run x 11) 103 9,short (run x 11) 103 9⟩ (nextBand h).2 e⟩

theorem dispatch (h : Ready x) (e : fired (run x 11)) : Wave (run x 11) (site 8) 21 := by
  have z : ∀ i : Fin 512,(states 11).testBit i.val=true →
      i.val.testBit 4=true → (flight 21).testBit (i.val%32)=true := by decide +kernel
  rw [raw] at e
  have d := z ⟨word (run x 11) 103 9,short (run x 11) 103 9⟩ (nextBand h).2 e
  have v : word (run x 11) 103 9%32=word (run x 11) 103 5 := by
    rw [←crop (run x 11) 103 5,←crop (run x 11) 103 6,←crop (run x 11) 103 7,
      ←crop (run x 11) 103 8,show 8+1=9 from rfl]
    omega
  dsimp only at d
  rw [v] at d
  exact ⟨(nextBand h).1.phase (by decide),d⟩

theorem report (h : Ready x) (e : fired (run x 11)) : first x 216 := by
  exact first.shift (u:=11) (t:=205) ((dispatch h e).signal (by decide))
    (fun _ l => quiet h (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
