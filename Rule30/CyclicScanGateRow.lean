import Rule30.CyclicScanGate

/-! Attach an inverse for just the clock and the three controls.
The initial western region is independent of all input values at fixed
length. The original scan region is translated 147 sites west. -/
namespace Rule30.CyclicScan.Gate
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
open Register (detector drive tape)
set_option Elab.async false

def row (w : Input) (b c d : Bool) : Row := fun i =>
  if i<lip w.length then Restart.under drive 0 (write w.length) (tape b c d) i
  else raw w (i+147)

def extent (m : Nat) := write m+45
def top (m : Nat) := launch m+87

def code (b c d : Bool) := Restart.install (fun v => extent (encode v).length)
  (fun v => top (encode v).length) (fun v => row (encode v) b c d)

variable {x : Row} {w : Input} {b c d : Bool} {t : Nat}

theorem west (w : Input) (b c d : Bool) :
    Restart.Past (row w b c d) (Restart.base (extent w.length)) := by
  have g := (Register.tail b c d).underneath (j:=0) (by decide) drive (write w.length)
  intro i hi
  unfold extent Restart.base at hi
  rw [row,if_pos (by unfold lip;omega)]
  exact g _ (by omega)

theorem encoded (v : List Bool) (b c d : Bool) :
    (code b c d).row v=row (encode v) b c d := by
  funext i
  by_cases h : i<top (encode v).length
  · exact Restart.installed (size:=fun v => extent (encode v).length)
      (endAt:=fun v => top (encode v).length) (row:=fun v => row (encode v) b c d)
      (w:=v) (west _ _ _ _) i h
  let m := (encode v).length
  have a : Restart.base (extent m)≤top m := by unfold Restart.base top extent launch;omega
  change ¬ i<top m at h
  rw [Encoding.row]
  dsimp only [code,Restart.install]
  rw [if_neg (by change ¬i<Restart.base (extent m);omega),
    dif_neg (by simp only [List.length_ofFn];unfold m at *;omega)]
  rw [row,if_neg (by unfold top launch at h;unfold lip;unfold m at h;omega),raw,
    if_neg (by unfold top m at h;omega),if_neg (by unfold top m at h;omega)]
  simp only [Station.code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
  change (tile false).testBit _=(tile false).testBit ((i+147-launch (encode v).length)%26).toNat
  apply congrArg ((tile false).testBit)
  unfold m top at *
  omega

theorem lower (w : Input) (b c d : Bool) :
    ∀ i, i< -(↑(write w.length):Int) →
      row w b c d i=Restart.under drive 0 (write w.length) (tape b c d) i := by
  intro i hi
  rw [row,lip,if_pos hi]

theorem above (w : Input) (b c d : Bool) (t : Nat) (i : Int) (l : lip w.length≤i) :
    frame (row w b c d) t i=frame (raw w) t (i+147) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin,row,if_neg (by omega)]
  | succ t ih =>
    rw [HiddenTile.advance,HiddenTile.advance,ih _ l,ih _ (by omega),ih _ (by omega),
      show i+1+147=i+147+1 by omega,show i+2+147=i+147+2 by omega]

theorem clocked (w : Input) (b c d : Bool) (t : Nat) (h : t<stage w.length) :
    Strip (frame (row w b c d) t) (lip w.length) 2 (drive t) := by
  obtain ⟨f,g⟩ := feed w t (by omega)
  rw [if_neg (by omega)] at g
  intro i hi
  rw [above _ _ _ _ _ _ (by omega)]
  rcases show i=0 ∨ i=1 by omega with e|e
  · rw [e,Int.natCast_zero,Int.add_zero,f,drive]
    cases lane false t (-1) <;> cases lane false t 0 <;> rfl
  rw [e,Int.natCast_one,show lip w.length+1+147=lip w.length+148 by omega,g,drive]
  cases lane false t (-1) <;> cases lane false t 0 <;> rfl

theorem exposed (w : Input) (b c d : Bool) :
    run (row w b c d) (stage w.length) (-1)=false ∧
    run (row w b c d) (stage w.length) 0=survives w := by
  obtain ⟨f,g⟩ := feed w (stage w.length) (Nat.le_refl _)
  rw [if_pos rfl] at g
  rw [←above w b c d _ _ (Int.le_refl _),frame,
    show lip w.length+↑(stage w.length)= -1 by unfold lip write;omega,lane,HiddenTile.clock,
    show stage w.length%17=9 by unfold stage;omega] at f
  rw [show lip w.length+148=lip w.length+1+147 by omega,
    ←above w b c d _ _ (by omega),frame,
    show lip w.length+1+↑(stage w.length)=0 by unfold lip write;omega] at g
  exact ⟨f,g⟩

end Rule30.CyclicScan.Gate
