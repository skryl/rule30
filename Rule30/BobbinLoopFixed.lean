import Rule30.BobbinLoopVerdict

/-!
One finite insertion between fixed periodic exteriors. The
insertion is constant except for a literal copy of source bit 8.
No orbit length or table of future turns is part of either input.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy.Bud (Stored check)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000
open HiddenTile.Birch (Exterior)

theorem firstRow : initial false=run (Orbit.row false) 69538 := by
  rw [initial,plain (holds 0).round,early,home,show 69538=Orbit.stamp (3*0+1)+1 by rfl,
    run_add,Orbit.shift,←run_add]

theorem west {n d : Nat} (h : Exterior (Orbit.row false) n d) :
    Exterior (initial false) (n+69538) d := by
  intro k
  let j : Int := -1-↑(n+69538+k)
  have z : run (view (Orbit.row false) (-↑d)) 69538 j=run (Orbit.row false) 69538 j := by
    apply light_cone
    intro i _ q
    have u : i< -↑n := by unfold j at q;omega
    rw [view]
    have w := h (-i-1-↑n).toNat
    rw [show (-1:Int)-↑(n+(-i-1-↑n).toNat+d)= -↑d+i by omega,
        show (-1:Int)-↑(n+(-i-1-↑n).toNat)=i by omega] at w
    exact w
  rw [HiddenTile.Fir.view_run,view,show -(↑d:Int)+j= -1-↑(n+69538+k+d) by unfold j;omega] at z
  rw [firstRow]
  exact z

theorem one (j : Int) : initial false j≠initial true j ↔ j=2563 :=
  relayChange _ j

theorem blank (b : Bool) (j : Int) (l : 133560≤j) : initial b j=false := by
  have z : initial b j=initial false j := by
    cases b
    · rfl
    exact Eq.symm (Decidable.byContradiction fun r => by have := (one j).mp r;omega)
  rw [z,firstRow]
  exact (Orbit.edge.after 69538).2 j (by omega)

def encode (y : Row) (n d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => y (-1-↑(n+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑n
  data w := List.ofFn fun i : Fin (133560+n) =>
    if -↑n+(↑i.val:Int)=2563 then w[8]?.getD false else y (-↑n+↑i.val)

theorem common {n d : Nat} (l : 0<d) (h : Exterior (initial false) n d) (b : Bool) :
    (encode (initial false) n d l).row (input 0 b)=initial b := by
  have same (j : Int) (q : j≠2563) : initial false j=initial b j := by
    cases b
    · rfl
    exact Decidable.byContradiction fun r => q ((one j).mp r)
  have ei : initial b 2563=b := by simp [initial,relay,Hub.replace]
  have ea := blank b
  generalize initial false=y at h same ⊢
  generalize initial b=z at same ei ea ⊢
  funext j
  rw [Encoding.row]
  simp only [encode]
  simp only [List.length_ofFn]
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [h.read l,show (-1:Int)-↑(n+(-↑n-j-1).toNat)=j by omega]
    exact same _ (by omega)
  split
  · rw [show -(↑n:Int)+↑(j- -↑n).toNat=j by omega]
    split
    next r =>
      subst j
      exact ei.symm
    next r => exact same _ r
  rw [ea j (by omega)]
  simp [Period.read]

theorem fixed : ∃ e : Encoding,∀ b,e.row (input 0 b)=initial b := by
  have r : Repeats repeatN 0 1 := ⟨by decide,fun _ _ => rfl⟩
  obtain ⟨n,d,l,_,h⟩ := r.exterior
  exact ⟨encode (initial false) (n+64012+69538) d l,common l (west (Tag.west h true))⟩

end Rule30.ForwardLoom.Bobbin.Loop
