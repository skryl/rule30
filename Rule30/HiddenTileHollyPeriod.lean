import Rule30.HiddenTileHollyStream
import Rule30.HiddenTileBirchTail
import Rule30.PacketSpatial

/-! An ultimately periodic control sequence needs only a finite
patch on a periodic western field, common to all eight inputs. -/
namespace Rule30.HiddenTile.Holly.Home
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)

def Repeats (f : Feed) (n p : Nat) := 0<p ∧ ∀i,n≤i → f (i+p)=f i

variable {x : Row} {s : Value} {f : Feed} {n p a d : Nat}

theorem Repeats.same (r : Repeats f n p) : supply f (n+p)=supply f n := by
  have g (k i : Nat) (l : n≤i) : build f (i+p) k=build f i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,r.2 i l,show i+p+1=i+1+p by omega,ih _ (by omega)]
  funext i
  rw [supply,supply,g _ n (by omega)]

theorem Repeats.returned (r : Repeats f n p) (g : Aligned x f 0 s) (i : Int)
    (l : i≤ -1-69537*↑(n+p)) :
    right x (69537*(n+p)) i=right x (69537*n) (i+↑(69537*p:Nat)) := by
  let j := i+69537*↑(n+p)
  have u := g.returned (n+p) j (by unfold j;omega)
  have w := g.returned n j (by unfold j;omega)
  rw [Nat.zero_add,r.same] at u
  rw [Nat.zero_add] at w
  rw [right,right,show i+↑(69537*(n+p):Nat)= j by unfold j;omega,
    show i+↑(69537*p:Nat)+↑(69537*n:Nat)= j by unfold j;omega,u,w]

def bound (k : Nat) := 69537*k+2^(2*(69537*k))

theorem Repeats.exterior (r : Repeats f n p) :
    ∃a d,0<d ∧ a+d≤bound (n+p) ∧ Exterior (supply f 0) a d := by
  have h := r.1
  have e := determines (d:=69537*p) (by omega)
    (t:=69537*(n+p)) (s:=69537*n) (by omega) (r.returned (initial f 0 0))
  obtain ⟨a,d,l,u,w⟩ := e.repeats
  refine ⟨69537*(n+p)+a,d,l,by unfold bound;omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(69537*(n+p)+a+k+d)= -1-↑(69537*(n+p)+a+k)-↑d by omega]
  have z := w (-1-↑(69537*(n+p)+a+k)) (by omega)
  rwa [pack,pack,if_pos (by omega),if_pos (by omega)] at z


def codeValue (w : List Bool) : Value :=
  ⟨(4*(w[0]?.getD false).toNat+2*(w[1]?.getD false).toNat+(w[2]?.getD false).toNat)%8,
    Nat.mod_lt _ (by decide)⟩

theorem reads (i : Value) :
    codeValue [i.val.testBit 2,i.val.testBit 1,i.val.testBit 0]=i := by decide +revert +kernel

def install (f : Feed) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => supply f 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+11) =>
    if i.val<a then supply f 0 (-↑a+↑i.val) else (data (entry (codeValue w))).testBit (i.val-a)

theorem loaded (l : 0<d) (e : Exterior (supply f 0) a d) (w : List Bool) :
    Aligned ((install f a d l).row w) f 0 (codeValue w) := by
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
  have u : width (entry (codeValue w))≤11 := (by decide : ∀i : Value,width (entry i)≤11) _
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
    show (0+(↑i:Int)- -↑a).toNat-a=i by omega]

theorem recurring (r : Repeats f n p) :
    ∃a d,∃l : 0<d,a+d≤bound (n+p) ∧
      ∀w,Aligned ((install f a d l).row w) f 0 (codeValue w) := by
  obtain ⟨a,d,l,u,e⟩ := r.exterior
  exact ⟨a,d,l,u,loaded l e⟩

end Rule30.HiddenTile.Holly.Home
