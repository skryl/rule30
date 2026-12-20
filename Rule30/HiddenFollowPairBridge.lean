import Rule30.HiddenFollowPairBridgeCheck
import Rule30.HiddenFollowPairStore
import Rule30.HiddenFollowPhaseTapCore

/-!
One converter accepts the pulse of the first matching pair, with
all earlier clock ticks certified and no assumption on later inputs.
The complete western continuation can be chosen independently.
-/
namespace Rule30.HiddenFollow.Pair.Converter
open HiddenTile
open HiddenTile.Fir (view)
open Phase
open Phase.Bridge (Arrival)
open Ruler (frame)

def level (t : Nat) := Pair.layer 764 root ((17+t)%34)

def install (j : Int) (x : Row) (f g : Bits) : Row := fun i =>
  if i<j then x i
  else if i<j+764 then (level 0).testBit (i-j).toNat
  else Pair.load f g (fun _ => false) (i-(j+748))

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem fit : root<2^764 := by decide +kernel

theorem charge : ∀i : Fin 34,
    level i.val<2^764 ∧ eff (level i.val)=pair (22+i.val) ∧
    tick (2^764*(clock false i.val%4)+level i.val)%2^764=level (i.val+1) := by
  decide +kernel

theorem parts (t : Nat) :
    level t<2^764 ∧ eff (level t)=pair (22+t) ∧
    tick (2^764*(clock false t%4)+level t)%2^764=level (t+1) := by
  have z := charge ⟨t%34,by omega⟩
  dsimp only [clock,level,HiddenFollow.Phase.pair] at z ⊢
  rwa [show (17+t%34)%34=(17+t)%34 by omega,show (22+t%34)%34=(22+t)%34 by omega,
    show t%34%17=t%17 by omega,show (17+(t%34+1))%34=(17+(t+1))%34 by omega] at z

theorem convert {y : Row} {j : Int} (s : Strip y j 764 root) (h : Relay.seam.On y (j+764)) :
    Arrival y j 5 State.low 591 := by
  have go (t : Nat) (l : t≤591) : (chart t).On (frame y t) j := by
    induction t with
    | zero =>
      rw [Ruler.origin]
      obtain ⟨i,l,w⟩ := h
      have u := Pace.join (j:=j+764) (l:=764)
        (by rwa [show j+764-↑(764:Nat)=j by omega]) w fit
      obtain ⟨a,c,d⟩ := first ⟨i,l⟩
      dsimp only at a c d
      rw [show j+764-↑(764:Nat)=j by omega,←c,←d] at u
      exact ⟨i,a,u⟩
    | succ t ih =>
      obtain ⟨i,z,r⟩ := ih (by omega)
      have v := List.all_eq_true.mp (closed ⟨t,l⟩) _ (List.mem_range.mpr z)
      rw [test,Bool.and_eq_true] at v
      exact Band.sound v.2 r
  refine ⟨?_,?_,by decide⟩
  · intro t l
    obtain ⟨i,z,r⟩ := go t (by omega)
    have v := List.all_eq_true.mp (closed ⟨t,l⟩) _ (List.mem_range.mpr z)
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at v
    exact ⟨_,fun k a => r k (Nat.lt_of_lt_of_le a v.1.1),v.1.2⟩
  obtain ⟨i,z,r⟩ := go 591 (by decide)
  obtain ⟨c,d⟩ := last ⟨i,z⟩
  dsimp only at c d
  rw [c,d] at r
  exact r

theorem prepare {y : Row} {j : Int} {t : Nat} (s : Strip y j 764 (level 0))
    (q : Quiet y (j+764) t) : Strip (frame y t) j 764 (level t) := by
  induction t with
  | zero => rw [Ruler.origin];exact s
  | succ t ih =>
    have w := ih (fun k l => q k (by omega))
    have v := Pace.join (j:=j+764) (l:=764)
      (by rwa [show j+764-↑(764:Nat)=j by omega]) (q t (by omega)) (parts t).1
    rw [show j+764-↑(764:Nat)=j by omega] at v
    exact v.next.trim (by decide) (parts t).2.2

theorem before {y : Row} {j : Int} {t : Nat} (s : Strip y j 764 (level 0))
    (q : Quiet y (j+764) t) : Border (frame y t) j (22+t) :=
  ⟨_,fun i l => prepare s q i (by omega),(parts t).2.1⟩

theorem translate {y : Row} {j : Int} {k : Nat} (s : Strip y j 764 (level 0))
    (q : Wave y (j+764) (mark k)) : Arrival y j 22 State.low (744+340*k) := by
  have w := prepare s q.1
  rw [level,show (17+mark k)%34=0 by unfold mark;omega,Pair.layer] at w
  obtain ⟨u,v,e⟩ := convert w q.2.1
  rw [←Ruler.add,show mark k+591=744+340*k by unfold mark;omega] at v
  refine ⟨?_,v,by change _=18%34;omega⟩
  intro t l
  by_cases b : t<mark k
  · exact before s (fun r m => q.1 r (by omega))
  have g := u (t-mark k) (by unfold mark at *;omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at g
  exact g.rephase (by unfold mark at *;omega)

variable (j : Int) (x : Row) (f g : Bits)

theorem west (i : Int) (l : i<j) : install j x f g i=x i := if_pos l

theorem body : Strip (install j x f g) j 764 (level 0) := by
  intro i l
  rw [install,if_neg (by omega),if_pos (by omega),show (j+↑i-j).toNat=i by omega]

theorem front (t n : Nat) :
    frame (install j x f g) t (j+764+↑n)=
    frame (Pair.load f g (fun _ => false)) t (16+↑n) := by
  have h : ∀i≥(16:Int),view (install j x f g) (j+748) i=Pair.load f g (fun _ => false) i := by
    intro i l
    rw [view,install,if_neg (by omega),if_neg (by omega),show j+748+i-(j+748)=i by omega]
  have u := Ruler.same h t (16+↑n) (by omega)
  rwa [Tap.plane,view,show j+748+(16+↑n)=j+764+↑n by omega] at u

theorem wait {t : Nat} (u : Quiet (Pair.load f g (fun _ => false)) 16 t) :
    Quiet (install j x f g) (j+764) t := by
  intro r l i a
  rw [front]
  exact u _ l _ a

theorem active {k : Nat} (h : Initial f g k) :
    Arrival (install j x f g) j 22 State.low (744+340*k) := by
  obtain ⟨q,⟨i,l,w⟩,e⟩ := (installed f g (fun _ => false)).arrival h
  refine translate (body j x f g) ⟨wait j x f g q,⟨i,l,?_⟩,e⟩
  intro r a
  rw [front]
  exact w _ a

theorem absent (h : ∀k,(f k && g k)=false) (t : Nat) :
    Border (frame (install j x f g) t) j (22+t) :=
  before (body j x f g) (wait j x f g ((installed f g (fun _ => false)).quiet h t))

end Rule30.HiddenFollow.Pair.Converter
