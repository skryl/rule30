import Rule30.HiddenTileHollySixteenTenCountSync
import Rule30.HiddenTileBirchTail
import Rule30.PacketSpatial

/-! A common finite patch on periodic exteriors for the moving
spin, the ten-state stationary permutation and the countdown. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)
open Fir (view)
open Routing.Op (LeftEq)

def limit (t d : Nat) := d+2^(2*t)

theorem repeating {t d : Nat} {y : Row} {i : Nibble} (l : 0<d) (u : d≤2*t)
    (g : LeftEq (view (run (place y i) t) (↑t-↑d)) y) :
    ∃a p,0<p ∧ a+p≤limit t d ∧ Exterior y a p := by
  have e := determines (r:=place y i) (d:=d) (a:= -1-↑d) l
    (t:=t) (s:=0) (by omega) (by
      intro k b
      have h := g (k+↑d) (by omega)
      rw [view,show (↑t:Int)-↑d+(k+↑d)=k+↑t by omega] at h
      rw [right,right,h,Int.ofNat_zero,Int.add_zero,run,place,if_pos (by omega)])
  obtain ⟨a,p,h,v,r⟩ := e.repeats
  refine ⟨d+a,p,h,by unfold limit;omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(d+a+k+p)= -1-↑(d+a+k)-↑p by omega]
  have z := r (-1-↑(d+a+k)) (by omega)
  rwa [place,place,if_pos (by omega),if_pos (by omega)] at z

def install (y : Row) (choose : List Bool → Nibble) (a p : Nat) (l : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => y (-1-↑(a+i.val))),by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+38) =>
    if i.val<a then y (-↑a+↑i.val) else (code (choose w)).testBit (i.val-a)

theorem installedPatch {y : Row} {a p : Nat} (choose : List Bool → Nibble)
    (l : 0<p) (e : Exterior y a p) (w : List Bool) :
    Ready ((install y choose a p l).row w) y (choose w) := by
  constructor
  · intro i hi
    rw [Encoding.row]
    simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    split
    · rename_i g
      simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
      rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega]
    rw [dif_pos (by omega),if_pos (by omega),show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]
  intro i hi
  have u : span (choose w)≤38 := (by decide : ∀i : Nibble,span i≤38) _
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
    show (0+(↑i:Int)- -↑a).toNat-a=i by omega]

theorem moving (choose : List Bool → Nibble) :
    ∃a p,∃l : 0<p,a+p≤limit 16 23 ∧
      ∀w,Ready ((install circulating choose a p l).row w) circulating (choose w) := by
  have e := placed circulating 0
  have h : Ready (place circulating 0) (feed circulating) 0 :=
    ⟨e.base.trans installed,e.word⟩
  have h' : LeftEq (view (run (place circulating 0) 16) (↑(16:Nat)-↑(23:Nat))) circulating := by
    rw [show (↑(16:Nat):Int)-↑(23:Nat)= -7 by decide]
    exact h.spin.base
  obtain ⟨a,p,l,u,e⟩ := repeating (t:=16) (d:=23) (i:=0) (y:=circulating)
    (by decide) (by decide) h'
  exact ⟨a,p,l,u,installedPatch _ l e⟩

namespace Ten

theorem stationary {y : Row} {i k : State}
    (g : Present (run (place y (key i)) period) y k) :
    ∃a p,0<p ∧ a+p≤limit period period ∧ Exterior y a p := by
  apply repeating (i:=key i) (by decide) (by omega)
  rw [Int.sub_self]
  intro j l
  rw [view,Int.zero_add]
  exact g.base _ l

def label (w : List Bool) : State := ⟨w.length%10,Nat.mod_lt _ (by decide)⟩

theorem reads (i : State) : label (List.replicate i.val false)=i := by
  apply Fin.ext
  simp only [label,List.length_replicate,Nat.mod_eq_of_lt i.isLt]

theorem recurring (choose : List Bool → State) :
    ∃a p,∃l : 0<p,a+p≤limit period period ∧
      ∀w,Present ((install supply (key ∘ choose) a p l).row w) supply (choose w) := by
  obtain ⟨a,p,l,u,e⟩ := stationary ((loaded supply 0).after 1)
  exact ⟨a,p,l,u,installedPatch _ l e⟩

namespace Count

theorem recurring (choose : List Bool → State) :
    ∃a p,∃l : 0<p,a+p≤limit period period ∧
      ∀w,Present ((install supply (key ∘ choose) a p l).row w) supply (choose w) := by
  obtain ⟨a,p,l,u,e⟩ := stationary (running (loaded supply 0) 1)
  exact ⟨a,p,l,u,installedPatch _ l e⟩

theorem alarmOnExteriors : ∃e : Encoding,∀w : List Bool,
    Present (e.row w) supply (label w) ∧ ((∃t,found (e.row w) t) ↔ stops (label w)) := by
  obtain ⟨a,p,l,_,h⟩ := recurring label
  exact ⟨install supply (key ∘ label) a p l,fun w => ⟨h w,appears (h w)⟩⟩

end Count
end Ten
end Rule30.HiddenTile.Holly.Home.Sixteen
