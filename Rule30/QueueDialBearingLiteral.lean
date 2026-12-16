import Rule30.QueueDialBearingScale

/-! The same finite patch supplies both the literal program and the changing tape bands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false

variable (p : CTS.Program) (w : Word)

def code (p : CTS.Program) : Encoding where
  left := ⟨List.ofFn fun i : Fin 143 => Flare.bit (38-1-↑i.val),
    by rw [List.length_ofFn];decide⟩
  right := (TrackOrigin.literal p).right
  start _ := 0
  data := (TrackOrigin.literal p).data

theorem encoded : (code p).row w=seed p w := by
  funext i
  rw [seed]
  split
  · rename_i l
    rw [Encoding.row]
    dsimp only [code]
    rw [if_pos l]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply Flare.same;omega
  rename_i l
  rw [←TrackOrigin.literalRow,Encoding.row,Encoding.row]
  dsimp only [code]
  rw [if_neg l,if_neg (by exact l)];rfl

theorem loaded : (clock p w).Enabled p := by
  apply List.ext_getElem
  · rw [Clock.table,List.length_ofFn]
  intro i h g
  simp only [Clock.table,List.getElem_ofFn]
  change frame (field p w) ((east p w).P-1) (base w+1+↑i)=_
  rw [Ruler.same (same p w) _ _ (by unfold base;omega)]
  have y := Flare.Focus.read (TrackOrigin.tag p w)
  have v : w.length+1+i<(TrackOrigin.tag p w).length := by
    rw [TrackOrigin.tag,List.length_cons,List.length_append];omega
  have u : ((east p w).table (TrackOrigin.tag p w).length (east p w).x)[w.length+1+i]'(by simp only [Clock.table,List.length_ofFn];exact v) =
      (TrackOrigin.tag p w)[w.length+1+i] := by
    change (east p w).table (TrackOrigin.tag p w).length (east p w).x=TrackOrigin.tag p w at y
    simp only [y]
  simp only [Clock.table,List.getElem_ofFn] at u
  have z : (east p w).d=0 := rfl
  have b : base w+1+↑i=(east p w).d+1+↑(w.length+1+i:Nat) := by unfold base;rw [z];omega
  rw [b]
  apply Eq.trans u
  simp only [TrackOrigin.tag,show w.length+1+i=w.length+i+1 by omega,List.getElem_cons_succ,
    List.getElem_append_right (Nat.le_add_right w.length i),Nat.add_sub_cancel_left]

def openAt (n : Nat) := launch (3*n) (flow p w n)

theorem parsed (n k : Nat) (v : Word) :
    (clock p w).parse ((clock p w).row (openAt p w n)) k v=true ↔
      k=3*n ∧ v=flow p w n :=
  (clock p w).parsed (show (clock p w).E+openAt p w n=launch (3*n) (flow p w n) from
    Nat.zero_add _) _ _

theorem move (n : Nat) (b : Bool) (v : Word) (g : flow p w n=b::v) :
    let a := openAt p w n
    let q := clock p w
    ∃d,0<d ∧ a+d=openAt p w (n+1) ∧ ∀t,q.Move p.size (data p).length (q.row a) t ↔ t=d := by
  intro a q
  have e := ForwardLoom.Spur.Walker.symbols p w n b v g
  refine ⟨cost p (3*n) b v,(crossed ..).1,?_,fun t => q.move (loaded p w) ?_ t⟩
  · rw [openAt,Nat.mul_succ,e]
    unfold a openAt
    rw [g,(crossed ..).2]
  · change 0+openAt p w n=launch (3*n) (b::v)
    rw [Nat.zero_add,openAt,g]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
