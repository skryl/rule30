import Rule30.HiddenTileCedarStream
import Rule30.HiddenTileBirchTail
import Rule30.PacketSpatial

/-! An ultimately periodic control sequence yields a finite patch between fixed
periodic exteriors. The translated return is on the western half-line
strictly behind the selector. The selector itself can change. -/
namespace Rule30.HiddenTile.Cedar
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)

def Repeats (f : Feed) (n p : Nat) := 0<p ∧ ∀i,n≤i → f (i+p)=f i

variable {x : Row} {s : Bool} {f : Feed} {n p a d : Nat}

theorem Repeats.same (r : Repeats f n p) : supply f (n+p)=supply f n := by
  have g (k i : Nat) (l : n≤i) : build f (i+p) k=build f i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,r.2 i l,show i+p+1=i+1+p by omega,ih _ (by omega)]
  funext i
  rw [supply,supply,g _ n (by omega)]

theorem Repeats.returned (r : Repeats f n p) (g : Aligned x f 0 s) (i : Int)
    (l : i≤ -1-21646*↑(n+p)) :
    right x (elapsed (n+p)) i=right x (elapsed n) (i+↑(21646*p:Nat)) := by
  let j := i+21646*↑(n+p)
  have u := g.returned (n+p) j (by unfold j;omega)
  have w := g.returned n j (by unfold j;omega)
  rw [Nat.zero_add,r.same] at u
  rw [Nat.zero_add] at w
  rw [right,right,show i+↑(elapsed (n+p))= -8688*↑(n+p)+j by unfold j elapsed;omega,
    show i+↑(21646*p:Nat)+↑(elapsed n)= -8688*↑n+j by unfold j elapsed;omega,u,w]

def bound (k : Nat) := 21646*k+2^(2*elapsed k)

theorem Repeats.exterior (r : Repeats f n p) (g : Aligned x f 0 s) :
    ∃a d,0<d ∧ a+d≤bound (n+p) ∧ Exterior x a d := by
  have h := r.1
  have e := determines (d:=21646*p) (by omega)
    (t:=elapsed (n+p)) (s:=elapsed n) (by unfold elapsed;omega) (r.returned g)
  obtain ⟨a,d,l,u,w⟩ := e.repeats
  refine ⟨21646*(n+p)+a,d,l,by unfold bound;omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(21646*(n+p)+a+k+d)= -1-↑(21646*(n+p)+a+k)-↑d by omega]
  exact w _ (by omega)

def install (f : Feed) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => supply f 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+1) =>
    if i.val=a then w.head?.getD false else supply f 0 (-↑a+↑i.val)

theorem loaded (l : 0<d) (e : Exterior (supply f 0) a d) (w : List Bool) :
    Aligned ((install f a d l).row w) f 0 (w.head?.getD false) := by
  constructor
  · rw [Encoding.row]
    simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [if_neg (by omega),dif_pos (by omega),if_pos (by omega)]
  intro i hi
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i g
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega]
  rw [dif_pos (by omega),if_neg (by omega),show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]

theorem recurring (r : Repeats f n p) :
    ∃a d,∃l : 0<d,a+d≤bound (n+p) ∧
      ∀w,Aligned ((install f a d l).row w) f 0 (w.head?.getD false) := by
  obtain ⟨a,d,l,u,e⟩ := r.exterior (supplied f 0)
  exact ⟨a,d,l,u,loaded l e⟩

end Rule30.HiddenTile.Cedar
