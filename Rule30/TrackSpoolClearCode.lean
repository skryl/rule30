import Rule30.TrackSpoolClearAlarm

/-!
Realize the board as a finite patch with the existing period-five
tails. At fixed input length each bit is a single independently
writable cell. Length is a parameter of the scheduled observation.
In particular, the all-live row itself does not encode length.
-/
namespace Rule30.TrackSpool.Clear
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1700000

def leftEdge (m : Nat) (z : Int) (bs : Word) := z-↑(span m bs)-7
def patchAt (m : Nat) (z : Int) (bs : Word) :=
  List.ofFn fun i : Fin (span m bs+10) => board z m bs (leftEdge m z bs+↑i.val)

def place (m : Nat) (f : Nat → Int) : Encoding :=
  ⟨Lanes.left,Lanes.right,fun w => leftEdge m (f w.length) w,fun w => patchAt m (f w.length) w⟩

theorem placed (m : Nat) (f : Nat → Int) (bs : Word) :
    (place m f).row bs=board (f bs.length) m bs := by
  have a : span m bs%5=0 := by unfold span;rw [Nat.mul_assoc];omega
  funext i
  simp only [Encoding.row,place,patchAt,List.length_ofFn]
  split
  · rename_i l
    rw [Lanes.leftBit,west _ _ _ _ (by unfold leftEdge span at l;unfold center;omega),
      Pulse.base]
    apply decide_eq_decide.mpr
    unfold leftEdge at *
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  rw [Lanes.rightBit,east _ _ _ _ (by unfold leftEdge at *;omega),Pulse.base]
  apply decide_eq_decide.mpr
  unfold leftEdge at *
  omega

def encoding (m : Nat) (f : Nat → Nat) := place m (fun n => origin m (f n) n)

theorem installed (m : Nat) (f : Nat → Nat) (bs : Word) :
    (encoding m f).row bs=mount m (f bs.length) bs :=
  placed _ _ _

variable {m : Nat} {bs : Word}

theorem atBit (a : 0<m) (f : Nat → Int) (j : Nat) (l : j<bs.length) :
    (place m f).row bs (site (f bs.length) m j)=bs[j] := by
  rw [placed,mark a (List.getElem?_eq_getElem l)]

theorem distinct (a : 0<m) (f : Nat → Int) {u v : Word} (w : u.length=v.length)
    (e : (place m f).row u=(place m f).row v) : u=v := by
  apply List.ext_getElem w
  intro j t p
  rw [←atBit a f j t,←atBit a f j p,w,e]

theorem oneCell (a : 0<m) (f : Nat → Int) {u v : Word} {j : Nat} (w : u.length=v.length)
    (same : ∀i<u.length,i≠j → u[i]?=v[i]?) (i : Int)
    (l : i≠site (f u.length) m j) :
    (place m f).row u i=(place m f).row v i := by
  by_cases b : ∃k<u.length,i=site (f u.length) m k
  · obtain ⟨k,h,rfl⟩ := b
    have p := same k h (by intro r;subst j;exact l rfl)
    have t : k<v.length := by omega
    rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem t,Option.some.injEq] at p
    rw [atBit a f k h,p,w,atBit a f k t]
  have g : ∀k<u.length,i≠site (f u.length) m k :=
    fun k h p => b ⟨k,h,p⟩
  rw [placed,placed,unchanged _ _ _ _ g,w]
  rw [w] at g
  exact (unchanged _ _ _ _ g).symm

end Rule30.TrackSpool.Clear
