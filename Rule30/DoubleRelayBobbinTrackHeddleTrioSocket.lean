import Rule30.DoubleRelayBobbinTrackHeddleTrioProgram

/-! The whole queue fits in four stationary cells. The five cells immediately west determine the read phase. Neither interpretation uses an elapsed time or a stored copy of the input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

open Rotor.Front.Pair.Compass.Queue.Flare (bit)

def phase (x : Row) := (x (-5)).toNat+2*(x (-4)).toNat+4*word x (-3) 3
def stripe (i : Nat) :=
  (bit (94+39*↑i)).toNat+2*(bit (95+39*↑i)).toNat+4*pad i

theorem markers (h : Ready x) (t : Nat) :
    (phase (run x t)=6 ↔ t%11=0) ∧
    (phase (run x t)=11 ↔ t%11=3) ∧
    (phase (run x t)=7 ↔ t%11=6) := by
  have g := h.always t
  have a : phase (run x t)=stripe (t%11) := by
    rw [phase,g.fixed,g.base (-5) (by decide),g.base (-4) (by decide),stripe]
    rw [show (96:Int)+39*↑(t%11)+(-5- -3)=94+39*↑(t%11) by omega,
      show (96:Int)+39*↑(t%11)+(-4- -3)=95+39*↑(t%11) by omega]
  rw [a]
  exact (show ∀i : Fin 11,(stripe i.val=6 ↔ i.val=0) ∧
    (stripe i.val=11 ↔ i.val=3) ∧ (stripe i.val=7 ↔ i.val=6) by decide +kernel)
    ⟨t%11,by omega⟩

def decode (x : Row) : Option (Config program) :=
  if phase x=6 then some (CTS.initial program [x 2,x 3])
  else if phase x=11 then some ⟨⟨1,by decide⟩,if x 1 then [x 0] else [x 0,x 1,x 2]⟩
  else if phase x=7 then some ⟨⟨2,by decide⟩,if x 3 then [x 3] else [x 3,x 2,x 0]⟩
  else none

private theorem fixed : ∀v : Bool,
    (field v 3).all (fun z => z.testBit 0 && (z.testBit 1 == !v) && z.testBit 2) ∧
    (field v 6).all (fun z => z.testBit 0 && z.testBit 2 && (z.testBit 3 == !v)) := by
  decide +kernel

theorem pins (h : Safe x b) :
    x 2=b ∧ x 3=true ∧
    run x 3 0=true ∧ run x 3 1=(!b) ∧ run x 3 2=true ∧
    run x 6 3=(!b) ∧ run x 6 2=true ∧ run x 6 0=true := by
  have v : 3<width b := by cases b <;> decide
  have a := List.all_eq_true.mp (fixed b).1 _ (h.evolves 3)
  have d := List.all_eq_true.mp (fixed b).2 _ (h.evolves 6)
  simp only [Bool.and_eq_true,beq_iff_eq] at a d
  rw [Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),
    Center.word_bit _ _ (by omega)] at a
  rw [Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),
    Center.word_bit _ _ (by omega)] at d
  exact ⟨h.result.1,h.result.2.1,a.1.1,a.1.2,a.2,d.2,d.1.2,d.1.1⟩

theorem block (h : Safe x b) :
    decode x=some (gate b) ∧ decode (run x 3)=some (mid b) ∧
      decode (run x 6)=some (last b) := by
  obtain ⟨a,c,d,e,f,g,l,r⟩ := pins h
  have p : phase x=6 := (markers h.1 0).1.mpr rfl
  have q : phase (run x 3)=11 := (markers h.1 3).2.1.mpr rfl
  have s : phase (run x 6)=7 := (markers h.1 6).2.2.mpr rfl
  cases b <;> simp [decode,p,q,s,a,c,d,e,f,g,l,r,gate,mid,last]

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
