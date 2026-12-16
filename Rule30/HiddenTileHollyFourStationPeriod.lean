import Rule30.HiddenTileHollyFourStationRun

/-! Periodic controls give a shared pair of periodic backgrounds for
all initial triples. The western period can depend on the controls. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)

def Repeats (p : Program) (n s : Nat) := 0<s ∧ ∀k,n≤k → p (k+s)=p k

variable {p : Program} {n s a d : Nat} {i : Value} {x : Row}

theorem Repeats.same (h : Repeats p n s) : deck p (n+s)=deck p n := by
  have a (m k : Nat) (l : n≤k) : build p (k+s) m=build p k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [build,build,h.2 k l,show k+s+1=k+1+s by omega,ih _ (by omega)]
  funext j
  rw [deck,deck,a _ n (by omega)]

theorem Repeats.returned (h : Repeats p n s) (g : Ready x p 0 i) (j : Int)
    (l : j≤ -1-69537*↑(n+s)) :
    right x (69537*(n+s)) j=right x (69537*n) (j+↑(69537*s:Nat)) := by
  let z := j+69537*↑(n+s)
  have u := (g.after (n+s)).base z (by unfold z;omega)
  have v := (g.after n).base z (by unfold z;omega)
  rw [Nat.zero_add,h.same] at u
  rw [Nat.zero_add] at v
  rw [right,right,show j+↑(69537*(n+s):Nat)=z by unfold z;omega,
    show j+↑(69537*s:Nat)+↑(69537*n:Nat)=z by unfold z;omega]
  exact u.trans v.symm

theorem Repeats.exterior (h : Repeats p n s) :
    ∃a d,0<d ∧ a+d≤bound (n+s) ∧ Exterior (deck p 0) a d := by
  have h0 := h.1
  have r := determines (d:=69537*s) (by omega)
    (t:=69537*(n+s)) (s:=69537*n) (by omega) (h.returned (initial p 0))
  obtain ⟨a,d,l,u,w⟩ := r.repeats
  refine ⟨69537*(n+s)+a,d,l,by unfold bound;omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(69537*(n+s)+a+k+d)= -1-↑(69537*(n+s)+a+k)-↑d by omega]
  have z := w (-1-↑(69537*(n+s)+a+k)) (by omega)
  rwa [pack,pack,if_pos (by omega),if_pos (by omega)] at z

def install (p : Program) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => deck p 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun j : Fin (a+11) =>
    if j.val<a then deck p 0 (-↑a+↑j.val)
    else (data (entry (Queue.input w))).testBit (j.val-a)

theorem loaded (l : 0<d) (e : Exterior (deck p 0) a d) (w : List Bool) :
    Ready ((install p a d l).row w) p 0 (Queue.input w) := by
  constructor
  · intro j hj
    rw [Encoding.row]
    simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    split
    · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
      rw [e.read l,show (-1:Int)-↑(a+(-↑a-j-1).toNat)=j by omega]
    rw [dif_pos (by omega),if_pos (by omega),show -(↑a:Int)+↑(j- -↑a).toNat=j by omega]
  intro j hj
  have u : width (entry (Queue.input w))≤11 := (by decide : ∀i : Value,width (entry i)≤11) _
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
    show (0+(↑j:Int)- -↑a).toNat-a=j by omega]

theorem periodic (h : Repeats p n s) :
    ∃e : Encoding,∀w,Ready (e.row w) p 0 (Queue.input w) := by
  obtain ⟨a,d,l,_,r⟩ := h.exterior
  exact ⟨install p a d l,loaded l r⟩

end Rule30.HiddenTile.Holly.Home.Four.Station
