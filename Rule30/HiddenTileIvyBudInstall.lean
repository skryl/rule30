import Rule30.HiddenTileIvyBudSupply

/-! Periodic exteriors common to all four inputs, with only
two literal sites for the choice of the initial packet. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)
open Willow (Slot)
open Twig (fill)
open Literal (Pins bits)

def Ready (x : Row) (n : Nat) (i : Slot) := Running (machine x) n i
def Starts (x : Row) (n : Nat) (i : Slot) :=
  Routing.Op.LeftEq x (supply n) ∧ Packet.Has x 0 8 (Literal.code i)
def bound (n : Nat) := length n+2^(2*length n)

variable {x : Row} {n a d : Nat} {i : Slot}

theorem Starts.ready (g : Starts x n i) : Running x n i :=
  Stage.literal (g.1.trans (installed _)) g.2

theorem returned (g : Aligned x n i) (j : Int)
    (l : j≤ -1-↑(length n)) :
    right x (length n) j=right x 0 (j+↑(length n)) := by
  rw [right,right,run,Int.natCast_zero,Int.add_zero,g.start.turn.base _ (by omega),g.base _ (by omega)]

theorem exterior (n : Nat) : ∃a d,0<d ∧ a+d≤bound n ∧ Exterior (supply n) a d := by
  have e := determines (d:=length n) (length.pos n)
    (t:=length n) (s:=0) (by omega) (returned (initial n 0))
  obtain ⟨a,d,l,u,w⟩ := e.repeats
  refine ⟨length n+a,d,l,by unfold bound;omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(length n+a+k+d)= -1-↑(length n+a+k)-↑d by omega]
  have z := w (-1-↑(length n+a+k)) (by omega)
  rwa [fill,fill,if_pos (by omega),if_pos (by omega)] at z

def install (n : Nat) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => supply n (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+8) =>
    if i.val<a then supply n (-↑a+↑i.val) else (Literal.code (Twig.input w)).testBit (i.val-a)

theorem loaded (l : 0<d) (e : Exterior (supply n) a d) (w : List Bool) :
    Starts ((install n a d l).row w) n (Twig.input w) := by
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

theorem literal (l : 0<d) (e : Exterior (supply n) a d) :
    Pins (here (install n a d l)) := by
  intro w v j
  let b := install n a d l
  have z (u : List Bool) : (here b).row u j=b.row u (j-16856) := by
    rw [←here.actual b,machine,Fir.view,show (16856:Int)+(j-16856)=j by omega]
  change (here b).row w j≠(here b).row v j ↔ _
  rw [z,z]
  have q (u : List Bool) : Starts (b.row u) n (Twig.input u) := loaded l e u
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
  have t (v : List Bool) : b.row v (j-16856)=(Literal.code (Twig.input v)).testBit u := by
    rw [show j-16856=0+(↑u:Int) by unfold u;omega]
    exact ((q v).2 u c).symm
  rw [t,t]
  rcases (show u=0 ∨ u=1 ∨ 2≤u by omega) with s|s|s
  · have y : j=16856 := by unfold u at s;omega
    simp [s,(bits _).1,Twig.input,Willow.pair.left,y]
  · have y : j=16857 := by unfold u at s;omega
    simp [s,(bits _).2.1,Twig.input,Willow.pair.right,y]
  rw [(bits _).2.2 ⟨u,c⟩ s,(bits _).2.2 ⟨u,c⟩ s]
  unfold u at s
  simp [show j≠16856 by omega,show j≠16857 by omega]

theorem installation (n : Nat) :
    ∃e : Encoding,Pins e ∧ ∀w,Ready (e.row w) n (Twig.input w) := by
  obtain ⟨a,d,l,_,h⟩ := exterior n
  refine ⟨here (install n a d l),literal l h,fun w => ?_⟩
  rw [Ready,here.actual]
  exact (loaded l h w).ready

end Rule30.HiddenTile.Ivy.Bud
