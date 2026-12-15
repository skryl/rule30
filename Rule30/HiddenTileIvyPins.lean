import Rule30.HiddenTileIvyEquiv

/-! A finite patch between periodic tails with exactly two
independent input cells at sites 16856 and 16857. -/
namespace Rule30.HiddenTile.Ivy.Literal
open Willow (Slot older newer)
open Twig (Feed input)
open Birch (Exterior)

def install (f : Feed) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => supply f 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+8) =>
    if i.val<a then supply f 0 (-↑a+↑i.val) else (code (input w)).testBit (i.val-a)

def Pins (e : Encoding) :=
  ∀w v j,e.row w j≠e.row v j ↔
    (j=16856 ∧ w[0]?.getD false≠v[0]?.getD false) ∨
    (j=16857 ∧ w[1]?.getD false≠v[1]?.getD false)

variable {x : Row} {i : Slot} {f : Feed} {a d n p : Nat}

theorem loaded (l : 0<d) (e : Exterior (supply f 0) a d) (w : List Bool) :
    Starts ((install f a d l).row w) f (input w) := by
  constructor
  · intro j hi
    rw [Encoding.row]
    simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    split
    · rename_i g
      simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
      rw [e.read l,show (-1:Int)-↑(a+(-↑a-j-1).toNat)=j by omega]
    rw [dif_pos (by omega),if_pos (by omega),show -(↑a:Int)+↑(j- -↑a).toNat=j by omega]
  intro j hi
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
    show (0+(↑j:Int)- -↑a).toNat-a=j by omega]

theorem Mounted.pins (g : Mounted x f i) : x 16856=older i ∧ x 16857=newer i := by
  exact ⟨(g.2 0 (by decide)).symm.trans (bits i).1,
    (g.2 1 (by decide)).symm.trans (bits i).2.1⟩

theorem literal (l : 0<d) (e : Exterior (supply f 0) a d) :
    Pins (here (install f a d l)) := by
  intro w v j
  let b := install f a d l
  have z (u : List Bool) : (here b).row u j=b.row u (j-16856) := by
    rw [←here.actual b,machine,Fir.view,show (16856:Int)+(j-16856)=j by omega]
  change (here b).row w j≠(here b).row v j ↔ _
  rw [z,z]
  have q (u : List Bool) : Starts (b.row u) f (input u) := loaded l e u
  by_cases h : j<16856
  · rw [(q w).1 _ (by omega),(q v).1 _ (by omega)]
    simp [show j≠16856 by omega,show j≠16857 by omega]
  by_cases g : 16864≤j
  · rw [Encoding.row,Encoding.row]
    simp only [b,install,List.length_ofFn]
    rw [if_neg (by omega),if_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
    simp [show j≠16856 by omega,show j≠16857 by omega]
  let u := (j-16856).toNat
  have c : u<8 := by unfold u;omega
  have t (v : List Bool) : b.row v (j-16856)=(code (input v)).testBit u := by
    rw [show j-16856=0+(↑u:Int) by unfold u;omega]
    exact ((q v).2 u c).symm
  rw [t,t]
  rcases (show u=0 ∨ u=1 ∨ 2≤u by omega) with s|s|s
  · have y : j=16856 := by unfold u at s;omega
    simp [s,(bits _).1,input,Willow.pair.left,y]
  · have y : j=16857 := by unfold u at s;omega
    simp [s,(bits _).2.1,input,Willow.pair.right,y]
  rw [(bits _).2.2 ⟨u,c⟩ s,(bits _).2.2 ⟨u,c⟩ s]
  unfold u at s
  simp [show j≠16856 by omega,show j≠16857 by omega]

theorem installation (g : Repeats f n p) :
    ∃e : Encoding,Pins e ∧ ∀w,Mounted (e.row w) f (input w) := by
  obtain ⟨a,d,l,_,h⟩ := g.exterior
  refine ⟨here (install f a d l),literal l h,fun w => ?_⟩
  rw [Mounted,here.actual]
  exact loaded l h w

end Rule30.HiddenTile.Ivy.Literal
