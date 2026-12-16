import Rule30.DoubleRelayBobbinTrackPulseLoopTail
import Rule30.Simulation

/-! A computable finite patch with a spatially periodic western tail.
Any finite input word starts at site three. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
open Plan
set_option Elab.async false

def left (b : Bool) : Period where
  bits := List.ofFn fun i : Fin (period b) => field b (frame b+i.val) 0
  positive := by rw [List.length_ofFn]; exact periodPositive _

def payload (w : List Bool) : Row :=
  fun i => w[(i-3).toNat]?.getD false

def startSite (b : Bool) := (1:Int)-frame b

def body (b : Bool) (w : List Bool) (i : Int) : Bool :=
  if i≤0 then field b (-i).toNat 0
  else if i<3 then decide (i=2) else payload w i

def code (b : Bool) : Encoding where
  left := left b
  right := ⟨[false],by decide⟩
  start _ := startSite b
  data w := List.ofFn fun i : Fin (frame b+2+w.length) => body b w (startSite b+i.val)

theorem westBit (b : Bool) (j : Nat) :
    (left b).read j=(plan b).west (frame b+j) 0 := by
  rw [repeats,←fields]
  simp [Period.read,left,List.get_eq_getElem]

theorem literal (b : Bool) (w : List Bool) :
    (code b).row w=(plan b).board (payload w) := by
  funext i
  by_cases s : i<startSite b
  · rw [Encoding.row,show (code b).start w=startSite b by rfl,if_pos s]
    change (left b).read (startSite b-i-1).toNat=_
    have p : i≤0 := by unfold startSite at s; omega
    rw [westBit,board,if_pos p]
    congr 1
    unfold startSite at s ⊢
    omega
  have a : (code b).start w=startSite b := rfl
  rw [Encoding.row,a,if_neg s]
  dsimp only [code]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show startSite b+↑(i-startSite b).toNat=i by omega,body,fields,board]
  · rename_i e
    rw [List.length_ofFn] at e
    have p : w.length≤(i-3).toNat := by unfold startSite at *; omega
    rw [Plan.east _ _ _ (by unfold startSite at *; omega),payload,List.getElem?_eq_none p]
    simp [Period.read]

theorem loaded (b : Bool) (w : List Bool) : (plan b).Installed ((code b).row w) := by
  rw [literal]
  exact Plan.loaded _ _

theorem read (b : Bool) (w : List Bool) (i : Nat) :
    (code b).row w (3+i)=w[i]?.getD false := by
  rw [literal,Plan.east _ _ _ (by omega),payload,show (3+↑i-3:Int).toNat=i by omega]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
