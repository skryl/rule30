import Rule30.HiddenTileIvyInsulation

/-! The same cut holds for the standard and literal initial
packets, arbitrary eastern extensions, and each of the two
individual occupied-veto experiments. -/
namespace Rule30.HiddenTile.Ivy
open Twig (Feed Strike)
open Routing.Op (LeftEq)
open Willow (Slot)
open Fir (view)

variable {x : Row} {f : Feed} {i : Slot} {k d j : Nat}

private theorem start (h : LeftEq (machine x) (supply f 0)) (j : Int) (l : j<0) :
    run x 0 j=reference f 0 j := by
  have z : probe+j<0 := by unfold probe;omega
  rw [←show machine x (probe+j)=run x 0 j by
      rw [run,machine,view,probe,show (16856:Int)+(-16856+j)=j by omega],h _ z]
  rw [reference,run,Twig.fill,if_pos z]

theorem veto.step (x : Row) (k d j t : Nat) (a : Int) (l : a<0) :
    veto x k d j (t+1) a=Rule30.step (veto x k d j t) a := by
  let u := period*k+(15977+d)
  by_cases g : u≤t
  · exact congrFun (Pine.afterEdit u t 1 g (943+↑j) x) a
  rw [veto,Alder.change,Alder.change,if_pos (show t<period*k+(15977+d) by omega)]
  split
  · rfl
  have z : t+1=period*k+(15977+d) := by omega
  rw [show t+1-(period*k+(15977+d))=0 by omega,run,Mast.flip,if_neg (by omega),←z]
  rfl

theorem Ready.insulated (g : Ready x f i) : Insulated (run x) f :=
  ⟨start g.base,fun _ _ _ => rfl,(Aligned.schedule g).ambient (trace x)⟩

theorem Ready.filtered (g : Ready x f i) (a : occupied x k) (v : Strike d j) :
    Insulated (veto x k d j) f := by
  refine ⟨?_,veto.step x k d j,
    (Aligned.filteredSchedule g (k:=k) a v).ambient (editedTrace x k d j)⟩
  intro b l
  rw [veto,Alder.change,if_pos (by omega)]
  exact start g.base b l

namespace Literal
theorem Mounted.insulated (g : Mounted x f i) : Insulated (run x) f :=
  ⟨start g.1,fun _ _ _ => rfl,(Starts.scheduled g).ambient (trace x)⟩

theorem Mounted.filtered (g : Mounted x f i) (a : occupied x k) (v : Strike d j) :
    Insulated (veto x k d j) f := by
  refine ⟨?_,veto.step x k d j,(Starts.filtered g (k:=k) a v).ambient (editedTrace x k d j)⟩
  intro b l
  rw [veto,Alder.change,if_pos (by omega)]
  exact start g.1 b l
end Literal

end Rule30.HiddenTile.Ivy
