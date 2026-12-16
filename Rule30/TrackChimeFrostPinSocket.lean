import Rule30.TrackChimeFrostPinQuiet

/-! Two adjacent ordinary bits initialize one post. Its first
instruction reads the right pin and the second reads the left.
Non-data instructions are independent of the pin values. -/
namespace Rule30.TrackChime.Frost.Pin
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Part parts)
set_option Elab.async false
set_option maxHeartbeats 500000

def setDigit (b : Bool) : Option Part → Option Part
  | some (.data _) => some (.data b)
  | v => v

def setPair (a b : Bool) (y : Fabric.Pair) := (setDigit b y.1,setDigit a y.2)

def fill (a b : Bool) : Grid.Post → Grid.Post
  | none => none
  | some (first,second) => some (first,setPair a b second.1,second.2)

variable (p : CTS.Program) (w : Word)

theorem digit (i : Nat) (x : Int) (e : x=2*↑(origin p w)+1-↑i) :
    setDigit (bits p w x) (parts p (zeros w.length))[i]?=(parts p w)[i]? := by
  unfold parts
  rw [widthZero,←head]
  by_cases g : i<(head (origin p w)).length
  · rw [List.getElem?_append_left g,List.getElem?_append_left g]
    unfold head
    by_cases y : i<origin p w
    · rw [List.getElem?_append_left (by rw [List.length_replicate];exact y),
        List.getElem?_replicate,if_pos y]
      rfl
    simp only [head,List.length_replicate,List.length_append,List.length_cons,List.length_nil] at g
    rw [List.getElem?_append_right (by rw [List.length_replicate];omega),
      List.length_replicate,show i-origin p w=0 by omega]
    rfl
  have h : (head (origin p w)).length≤i := by omega
  rw [List.getElem?_append_right h,List.getElem?_append_right h,
    List.getElem?_map,List.getElem?_map]
  let j := i-(head (origin p w)).length
  change setDigit (bits p w x) ((zeros w.length)[j]?.map Part.data)=w[j]?.map Part.data
  by_cases l : j<w.length
  · have a : x=↑(origin p w)-↑j := by
      simp only [j,head,List.length_replicate,List.length_append,List.length_cons,List.length_nil]
      simp only [head,List.length_replicate,List.length_append,List.length_cons,List.length_nil] at h
      omega
    rw [a,pin p w j l,List.getElem?_eq_getElem (by rw [length];omega),List.getElem?_eq_getElem l]
    rfl
  rw [List.getElem?_eq_none (by rw [length];omega),List.getElem?_eq_none (by omega)]
  rfl

theorem positioned (u : Nat) (x : Int) (e : x=2*↑(origin p w)-2*↑u) :
    setPair (bits p w x) (bits p w (x+1)) (Fabric.lay (parts p (zeros w.length)) u)=
      Fabric.lay (parts p w) u :=
  Prod.ext (digit p w (2*u) (x+1) (by omega)) (digit p w (2*u+1) x (by omega))

theorem placed (u n : Nat) (x : Int) (e : x=2*↑(origin p w)-2*↑u)
    (l : n≤origin p w+1) :
    fill (bits p w x) (bits p w (x+1)) (Grid.load p (zeros w.length) u n)=Grid.load p w u n := by
  simp only [Grid.load,stage,fill,positioned p w u x e,equalState _ _ _ n l,
    Slate.widthChain,widthZero]

theorem startAt (x : Int) :
    let f := Grid.startup p (zeros w.length) x
    let g := Grid.startup p w x
    fill (bits p w x) (bits p w (x+1)) f.1=g.1 ∧ f.2=g.2 ∧
      (Grid.feed f.1 f.2).2=(Grid.feed g.1 g.2).2 := by
  simp only [Grid.startup,widthZero]
  split
  · rename_i h
    let n := x.toNat/2
    let u := origin p w-n
    have l : n≤origin p w := by unfold n;omega
    have e : x=2*↑(origin p w)-2*↑u := by unfold u n;omega
    rw [sameInput p w u n l]
    by_cases r : n=0
    · rw [if_pos r,if_pos r];exact ⟨rfl,rfl,rfl⟩
    rw [if_neg r,if_neg r]
    refine ⟨placed p w u n _ e (by omega),rfl,?_⟩
    rw [←sameInput p w u n l,Grid.feeding,sameInput p w _ n l,sameInput p w _ n l,Grid.feeding]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.TrackChime.Frost.Pin
