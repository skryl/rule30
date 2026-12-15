import Rule30.HiddenTileHollyDirect

/-! Twelve spins at the end of the previous cycle match the
three-pin loader. Consequently the live clock already repeats
from tick zero, including the whole 156-tick conversion interval. -/
namespace Rule30.HiddenTile.Holly.Home.Direct

open Fir (view)
open Routing.Op (LeftEq)
open Queue (Fits)
open Ivy.Fifo (line)
open CTS (Program)

def Closed (m : Map) :=
  ∃a : Code,cost a=780 ∧ operations (control m)=a++List.replicate 12 0

variable {x y : Row} {i : Value} {m : Map} {f : Feed} {p : Program} {k t : Nat}
    {w : List Bool}

theorem Closed.before (h : Closed m) (g : Cycle x i m y) :
    LeftEq (view (run x 69381) 72) (batch commands y) := by
  have v : Packet (view (run x 59241) 4752) (write (control m) y) (arrive (label i)) :=
    Flight.read (n:=5752) (f:=m) (y:=y) (x:=x) (i:=i) ⟨by decide,g⟩
  obtain ⟨a,b,r⟩ := h
  rw [write,r,Holly.load.add] at v
  have e := (Held.step (a:=a) (y:=load (List.replicate 12 0) y) v).base
  rw [b] at e
  have u : Recurrent.frame (view (run x 59241) 4752) 780=view (run x 69381) 72 := by
    funext j
    rw [Recurrent.frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [u] at e
  exact e

theorem Ready.initial (g : Ready x f i) (h : Repeats f 0 (k+1)) (a : Closed (f k))
    (l : t≤156) : run x (t+period*(k+1)) sensor=run x t sensor := by
  have z := a.before (g.after.stage k)
  rw [orbit,←run_add,←run_add,show 156+(period*k+69381)=period*(k+1) by unfold period;omega] at z
  have r := h.same
  rw [Nat.zero_add] at r
  rw [r] at z
  rw [Nat.add_comm,run_add]
  apply light_cone
  intro j _ u
  have q : j-72<0 := by unfold sensor at u;omega
  have v := (z _ q).trans (g.base _ q).symm
  rwa [view,view,show (72:Int)+(j-72)=j by omega] at v

theorem Loaded.live (g : Loaded x p w) (a : Fits p w) (h : Closed (feed p (p.size-1)))
    (l : ∀u,line p w u≠[]) (t : Nat) :
    run x (t+period*p.size) sensor=run x t sensor := by
  by_cases b : t≤156
  · have e : p.size-1+1=p.size := by have := p.positive;omega
    have r := Ready.initial (k:=p.size-1) g (by rw [e];exact cyclic p) h b
    rwa [e] at r
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 156≤t by omega)
  rw [Nat.add_assoc,run_add,run_add x 156]
  apply (Ready.after g).forever (cyclic p) _ v
  intro u
  rw [stateAt a,ne_eq,reserved,(a u).empty]
  exact l u

theorem Ready.same (g : Ready x f i) (h : Ready y f v) (l : t≤156) :
    run x t sensor=run y t sensor := by
  apply light_cone
  intro j _ u
  have q : j-72<0 := by unfold sensor at u;omega
  have a := (g.base _ q).trans (h.base _ q).symm
  rwa [view,view,show (72:Int)+(j-72)=j by omega] at a

theorem Loaded.difference (g : Loaded x p w) (a : Fits p w)
    (h : Loaded y p v) (b : Fits p v) (s : ∀u,line p v u≠[]) (t : Nat) :
    run x t sensor≠run y t sensor ↔
      ∃k,t=156+mark k ∧ line p w k=[] := by
  by_cases l : t≤156
  · rw [Ready.same g h l]
    simp only [ne_eq,not_true_eq_false,false_iff]
    rintro ⟨k,rfl,_⟩
    unfold mark at l
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 156≤t by omega)
  have q : run (run y 156) u sensor=rhythm (feed p) u := by
    apply Decidable.byContradiction
    intro e
    have z := (((Ready.after h).trace u).mp e).2
    rw [stateAt b,reserved,(b _).empty] at z
    exact s _ z
  rw [run_add,run_add y,q,(Ready.after g).trace,stateAt a,reserved,(a _).empty]
  constructor
  · rintro ⟨d,e⟩
    exact ⟨u/period,by unfold mark period at *;omega,e⟩
  rintro ⟨k,d,e⟩
  unfold mark period at *
  rw [show u%69537=1291 by omega,show u/69537=k by omega]
  exact ⟨rfl,e⟩

end Rule30.HiddenTile.Holly.Home.Direct
