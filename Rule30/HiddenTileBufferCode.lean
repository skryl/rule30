import Rule30.HiddenTileBufferChain

/-! A finite patch between the two fixed periods of the register.
Each command adds a fixed number of sites and ticks. The base,
entry point, read time and length are all data independent. -/
namespace Rule30.HiddenTile.Buffer
open Restart (Bits Past base install installed)
open Register (detector drive)

def amount (n k : Nat) := endTime n+45+duration k
def board (rs : List Command) : Row := fun i =>
  let n := margin rs.length
  if i<origin n rs.length then chain n rs i
  else (0x2ad4 : Nat).testBit (i-origin n rs.length).toNat

theorem west (n : Nat) (rs : List Command) : Past (chain n rs) (base (amount n rs.length)) := by
  induction rs with
  | nil =>
    have g := (Register.tail false false false).underneath (j:=0) (by decide) drive (endTime n)
    intro i hi
    rw [chain,terminal,if_pos (by unfold base amount at hi;unfold boundary;omega)]
    exact g _ (by unfold base amount at hi;omega)
  | cons a rs ih =>
    let j := origin n (a::rs).length
    let b := base (amount n rs.length)
    have l : b≤j-141 := by unfold b base j origin center;rw [List.length_cons];omega
    have f := ih.underneath l (tone a.clear) 48
    have u : Past (window j a.clear (chain n rs)) (b-4*48) := by
      intro i hi
      rw [window,if_pos (by omega)]
      exact f _ (by omega)
    have g := u.underneath (j:=j-124) (by omega) idlePair 782
    have v : base (amount n (a::rs).length)=b-4*48-4*782 := by
      unfold b base amount duration
      rw [List.length_cons];omega
    intro i hi
    rw [v] at hi
    rw [chain,paint,if_pos (by change i<j-906;omega)]
    exact g _ (by omega)

theorem outer (rs : List Command) :
    Past (board rs) (base (amount (margin rs.length) rs.length)) := by
  intro i hi
  rw [board]
  rw [if_pos (by unfold base at hi;unfold origin center;omega)]
  exact west _ _ i hi

def code (commands : Bits → List Command) :=
  install (fun w => amount (margin (commands w).length) (commands w).length)
    (fun w => origin (margin (commands w).length) (commands w).length+26)
    (fun w => board (commands w))

theorem initial (commands : Bits → List Command) (w : Bits) :
    State ((code commands).row w) (margin (commands w).length) false (commands w) := by
  have h := installed
    (size:=fun w => amount (margin (commands w).length) (commands w).length)
    (endAt:=fun w => origin (margin (commands w).length) (commands w).length+26)
    (row:=fun w => board (commands w)) (w:=w) (outer (commands w))
  change ∀ i, i<origin (margin (commands w).length) (commands w).length+26 →
    (code commands).row w i=board (commands w) i at h
  constructor
  · refine ⟨fun t l => False.elim (Nat.not_lt_zero _ l),?_⟩
    rw [show wait false=0 by decide,Ruler.origin]
    refine ⟨0,by decide,?_⟩
    rw [show Pace.seam.width 0=26 by decide,show Pace.seam.value 0=0x2ad4 by decide]
    intro i hi
    rw [h _ (by omega),board]
    let j := origin (margin (commands w).length) (commands w).length
    rw [if_neg (by omega),show (j+↑i-j).toNat=i by omega]
  intro i hi
  rw [h _ (by omega),board]
  rw [if_pos hi]

theorem correct (commands : Bits → List Command) (w : Bits) (t : Nat) :
    detector.fires (run ((code commands).row w) t) ↔
      t=read (commands w).length ∧ applyAll false (commands w)=true :=
  (initial commands w).correct t

theorem eventually (commands : Bits → List Command) (w : Bits) :
    detector.eventually ((code commands).row w) ↔ applyAll false (commands w)=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((correct commands w t).mp h).2
  intro l
  exact ⟨_,(correct commands w _).mpr ⟨rfl,l⟩⟩

theorem bounds (commands : Bits → List Command) (w : Bits) :
    read (commands w).length=351+62914*(commands w).length ∧
    ((code commands).data w).length=1669+260927*(commands w).length := by
  simp only [code,install,List.length_ofFn]
  unfold read duration endTime spanTime margin origin center base amount
  unfold endTime spanTime duration
  omega

end Rule30.HiddenTile.Buffer
