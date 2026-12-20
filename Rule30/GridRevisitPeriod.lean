import Rule30.GridRevisitSupply
import Rule30.HiddenTileBirchTail
import Rule30.PacketSpatial

/-!
An ultimately periodic instruction supply gives a finite alteration
of two periodic exteriors. The two initial register values change
exactly one site. All unedited reads take place at that site.
-/
namespace Rule30.Grid.Revisit.Threshold
open HiddenTile
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def Repeats (f : Feed) (n p : Nat) := 0<p ∧ ∀i, n≤i → f (i+p)=f i

variable {f : Feed} {n p a d : Nat}

theorem Repeats.same (r : Repeats f n p) : supply f (n+p)=supply f n := by
  have g (k i : Nat) (l : n≤i) : build f (i+p) k=build f i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,r.2 i l,show i+p+1=i+1+p by omega,ih _ (by omega)]
  funext j
  rw [supply,supply,g _ n (by omega)]

theorem later (f : Feed) (n p : Nat) :
    visits f 0 n+p≤visits f 0 (n+p) := by
  induction p with
  | zero => exact Nat.le_refl _
  | succ p ih =>
    rw [Nat.add_succ, Nat.add_succ,visits]
    unfold Job.duration
    omega

def bound (f : Feed) (k : Nat) := visits f 0 k+2^(2*visits f 0 k)

theorem Repeats.exterior (r : Repeats f n p) (v : Valid f) :
    ∃ a d, 0<d ∧ a+d≤bound f (n+p) ∧ Birch.Exterior (supply f 0) a d := by
  have h := r.1
  have l := later f n p
  let t := visits f 0 (n+p)
  let s := visits f 0 n
  have g : ∀i : Int, i≤ -1-(↑t:Int) →
      right (seed f false) t i=right (seed f false) s (i+↑(t-s:Nat)) := by
    intro i hi
    have u := ((initial f false).after v (n+p)).west (i+↑t) (by omega)
    have w := ((initial f false).after v n).west (i+↑t) (by omega)
    rw [Nat.zero_add,r.same] at u
    rw [Nat.zero_add] at w
    rw [right,right,show i+↑(t-s:Nat)+↑s=i+↑t by unfold t s;omega]
    exact u.trans w.symm
  have e := determines (d:=t-s) (by unfold t s;omega)
    (t:=t) (s:=s) (by unfold t s;omega) g
  obtain ⟨a,d,m,u,w⟩ := e.repeats
  refine ⟨t+a,d,m,by unfold bound;unfold t at *;omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(t+a+k+d)= -1-↑(t+a+k)-↑d by omega]
  have z := w (-1-↑(t+a+k)) (by omega)
  rwa [seed,seed,if_neg (by omega),if_neg (by omega)] at z

def code (f : Feed) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn fun i : Fin d => supply f 0 (-1-↑(a+i.val)),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+1) =>
    if i.val<a then supply f 0 (-↑a+↑i.val) else w.headD false

theorem installedCode (l : 0<d) (e : Birch.Exterior (supply f 0) a d) (w : List Bool) :
    At ((code f a d l).row w) (w.headD false) (supply f 0) := by
  constructor
  · rw [Encoding.row]
    simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega)]
  intro i hi
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega]
  rw [dif_pos (by omega),if_pos (by omega),show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]

theorem recurring (v : Valid f) (r : Repeats f n p) :
    ∃a d, ∃l : 0<d, a+d≤bound f (n+p) ∧ ∀w k,
      At (run ((code f a d l).row w) (visits f 0 k))
        (state f 0 (w.headD false) k) (supply f k) := by
  obtain ⟨a,d,l,u,e⟩ := r.exterior v
  refine ⟨a,d,l,u,fun w k => ?_⟩
  have h := (installedCode l e w).after v k
  rw [Nat.zero_add] at h
  exact h

end Rule30.Grid.Revisit.Threshold
