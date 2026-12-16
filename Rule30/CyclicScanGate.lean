import Rule30.CyclicScanContact
import Rule30.HiddenTileRegisterCode

/-! After the original bank, use two extra middle crossings.
The generated survival bit is the first change allowed in an otherwise
common pair sequence. It can enter a stationary Register directly. -/
namespace Rule30.CyclicScan.Gate
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
open Register (detector drive tape)
set_option Elab.async false

def stage (m : Nat) := 213+14297*m
def write (m : Nat) := stage m+1
def lip (m : Nat) : Int := -↑(write m)
def line (w : Input) := tracks w ++ [middle,middle]
def survives (w : Input) := decide (0 < high w)

theorem size (w : Input) :
    launch w.length-↑(width (line w))=lip w.length+148 ∧
    68+ticks (line w)+9=stage w.length+170*high w ∧
    offset (line w)%17=0 ∧ ticks (line w)%17=0 := by
  have a := bankSize w
  unfold line
  rw [width_append,ticks_append,offset_append,show width [middle,middle]=156 by decide,
    show ticks [middle,middle]=136 by decide,show offset [middle,middle]=0 by decide]
  unfold launch lip write stage;omega

theorem ready (w : Input) :
    Installed (raw w) (launch w.length) (line w++[middle]) := by
  have z := installed w
  rw [show pieces w=(line w++[middle])++Balance.blanks 17 by
    unfold pieces runway line
    rw [List.append_assoc,List.append_assoc,List.append_assoc]
    rfl] at z
  exact ⟨Curtain.trim z.1,z.2⟩

theorem feed (w : Input) (t : Nat) (l : t≤stage w.length) :
    frame (raw w) t (lip w.length+147)=lane false t (-1) ∧
    frame (raw w) t (lip w.length+148)=
      (if t=stage w.length then survives w else lane false t 0) := by
  obtain ⟨e,a,q,f⟩ := size w
  by_cases h : t<68
  · obtain ⟨c,g⟩ := (ready w).approach t (by omega)
    have b := c.endOf.phase_eq (q:=t) (by omega)
    rw [e] at b
    obtain ⟨u,v⟩ := HiddenTile.guard false ⟨t,h⟩
    have r := (Curtain.trim c).bottom (g.trim u v)
    rw [e,lane,clock,show (t+offset (line w))%17=t%17 by omega] at r
    rw [if_neg (by unfold stage;omega)]
    refine ⟨?_,r⟩
    have z := Balance.lowBits ⟨t%17,by omega⟩ ⟨1,by decide⟩
    dsimp only [body,lane] at z
    rw [Nat.mod_mod,clock_mod,if_pos (by decide)] at z
    rw [show lip w.length+147=lip w.length+148-↑(span middle)+↑(77:Nat) by
      change _=lip w.length+148-↑(78:Nat)+_;omega,b.1 _ (by decide)]
    exact z
  have r := Register.feed (ready w).wake (I:=lip w.length+146)
    (by omega) q f (t:=t-68) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega),
    show lip w.length+146+1=lip w.length+147 by omega,
    show lip w.length+146+2=lip w.length+148 by omega] at r
  unfold lane clock at r ⊢
  rw [show (t-68)%17=t%17 by omega] at r
  rw [r.1,r.2]
  refine ⟨rfl,?_⟩
  by_cases b : t=stage w.length
  · rw [if_pos b,survives]
    by_cases p : 0<high w
    · rw [if_neg (by omega),decide_eq_true p,show t%17=9 by unfold stage at b;omega]
      rfl
    rw [if_pos (by omega),decide_eq_false p]
  rw [if_neg (by omega),if_neg b]

end Rule30.CyclicScan.Gate
