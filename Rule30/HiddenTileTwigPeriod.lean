import Rule30.HiddenTileTwigStream
import Rule30.HiddenTileBirchTail
import Rule30.PacketSpatial

/-! An ultimately periodic control sequence needs only a finite
patch on a periodic western field, common to all four inputs. -/
namespace Rule30.HiddenTile.Twig
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)
open Willow (Slot pair encode)
open Two.Feedback.Five (packet)

def Repeats (f : Feed) (n p : Nat) := 0<p ∧ ∀i,n≤i → f (i+p)=f i

variable {x : Row} {s : Slot} {f : Feed} {n p a d : Nat}

theorem Repeats.same (r : Repeats f n p) : supply f (n+p)=supply f n := by
  have g (k i : Nat) (l : n≤i) : build f (i+p) k=build f i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,r.2 i l,show i+p+1=i+1+p by omega,ih _ (by omega)]
  funext i
  rw [supply,supply,g _ n (by omega)]

theorem Repeats.returned (r : Repeats f n p) (g : Aligned x (supply f) 0 s) (i : Int)
    (l : i≤ -1-39485*↑(n+p)) :
    right x (23509*(n+p)) i=right x (23509*n) (i+↑(39485*p:Nat)) := by
  let j := i+39485*↑(n+p)
  have u := g.returned (n+p) j (by unfold j;omega)
  have w := g.returned n j (by unfold j;omega)
  rw [Nat.zero_add,r.same] at u
  rw [Nat.zero_add] at w
  rw [right,right,show i+↑(23509*(n+p):Nat)= -15976*↑(n+p)+j by unfold j;omega,
    show i+↑(39485*p:Nat)+↑(23509*n:Nat)= -15976*↑n+j by unfold j;omega,u,w]

def bound (k : Nat) := 39485*k+2^(2*(23509*k))

theorem Repeats.exterior (r : Repeats f n p) :
    ∃a d,0<d ∧ a+d≤bound (n+p) ∧ Exterior (supply f 0) a d := by
  have h := r.1
  have e := determines (d:=39485*p) (by omega)
    (t:=23509*(n+p)) (s:=23509*n) (by omega) (r.returned (initial (supply f) 0 0))
  obtain ⟨a,d,l,u,w⟩ := e.repeats
  refine ⟨39485*(n+p)+a,d,l,by unfold bound;omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(39485*(n+p)+a+k+d)= -1-↑(39485*(n+p)+a+k)-↑d by omega]
  have z := w (-1-↑(39485*(n+p)+a+k)) (by omega)
  rwa [fill,fill,if_pos (by omega),if_pos (by omega)] at z

def input (w : List Bool) := pair (w[0]?.getD false) (w[1]?.getD false)

def install (f : Feed) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => supply f 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+8) =>
    if i.val<a then supply f 0 (-↑a+↑i.val) else (packet (encode (input w))).testBit (i.val-a)

theorem packed (l : 0<d) (e : Exterior (supply f 0) a d) (w : List Bool) :
    Aligned ((install f a d l).row w) (supply f) 0 (input w) := by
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
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
    show (0+(↑i:Int)- -↑a).toNat-a=i by omega]

theorem recurring (r : Repeats f n p) :
    ∃a d,∃l : 0<d,a+d≤bound (n+p) ∧
      ∀w,Aligned ((install f a d l).row w) (supply f) 0 (input w) := by
  obtain ⟨a,d,l,u,e⟩ := r.exterior
  exact ⟨a,d,l,u,packed l e⟩

end Rule30.HiddenTile.Twig
