import Rule30.WatchHeadChipInput

/-! A finite patch between a period-3495 exterior and a zero exterior.
At most fourteen pace cards are included in the patch to align the
left exterior. Neither choice of exterior depends on the program. -/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (Rail Quiet)

def pad (us : Program) := (15-us.length%15)%15
def width (us : Program) := 962*us.length + 233*pad us
def cells (q : Bool) (us : Program) :=
  List.ofFn fun i : Fin (width us+5) => input q (load us blank) (↑i.val-↑(width us))

def outside : Period :=
  ⟨List.ofFn fun i : Fin 3495 => read blank 8 i.val,by rw [List.length_ofFn];decide⟩

def zero : Period := ⟨[false],by decide⟩

def install (f : List Bool → Program) (b : List Bool → Bool) : Encoding where
  left := outside
  right := zero
  start := fun w => -↑(width (f w))
  data := fun w => cells (b w) (f w)

theorem edge (us : Program) (i : Nat) :
    read (load us blank) 8 (width us+i)=outside.read i := by
  simp only [Period.read,outside,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  rw [width,Nat.add_assoc,read_load,read_blank,read_blank]
  have e : (8+37*us.length+7*((233*pad us+i)/233))%15=(8+7*(i%3495/233))%15 := by
    unfold pad
    omega
  rw [Card.samePhase _ e,show (233*pad us+i)%233=(i%3495)%233 by omega]

theorem zero_read (i : Nat) : zero.read i=false := by
  simp [Period.read,zero]

theorem realization (f : List Bool → Program) (b : List Bool → Bool) (w : List Bool) :
    (install f b).row w=input (b w) (load (f w) blank) := by
  funext j
  let us := f w
  let q := b w
  change (if j< -↑(width us) then outside.read (-↑(width us)-j-1).toNat else
    let k := (j- -↑(width us)).toNat
    if h : k<(cells q us).length then (cells q us).get ⟨k,h⟩
    else zero.read (k-(cells q us).length))=input q (load us blank) j
  split
  · rw [input,if_pos (by omega),←edge us]
    congr 1
    omega
  dsimp only
  split
  · simp only [cells,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (↑(j- -↑(width us)).toNat:Int)-↑(width us)=j by omega]
  rename_i h
  simp only [cells,List.length_ofFn] at h
  rw [zero_read,input,if_neg (by omega),if_neg (by omega)]

theorem active (f : List Bool → Program) (b : List Bool → Bool) (w : List Bool) :
    Live ((install f b).row w) 0 (b w) (load (f w) blank) := by
  rw [realization]
  exact launch _ _

theorem correct (f : List Bool → Program) (b : List Bool → Bool) (w : List Bool) :
    (∃ t,report ((install f b).row w) t) ↔ answer (b w) (f w)=true :=
  exactly _ (active f b w)

end Rule30.HeadChip
