import Rule30.HiddenFollowCountdownCheck
import Rule30.HiddenFollowCrossInput

/-!
In one 2388-tick beat the period-34 pulse travels through two
read sections. The marker stays silent during every nonfinal beat.
The remaining number of beats drops by one at the very same site.
-/
namespace Rule30.HiddenFollow.Phase.Countdown
open HiddenTile
open HiddenTile.Fir (view view_run)
open Packet (Has)
open Tap (Supply)
open Bridge (Arrival)
open Ruler (frame)

def Counter (x : Row) (j : Int) (k : Nat) :=
  Supply x j 4 ∧ Arrival x j 4 State.base (612*k)

def Idle (x : Row) (j : Int) :=
  Supply x j 4 ∧ ∀i,Border (frame x i) j (4+i)

variable {x : Row} {j : Int} {k p n a e t z r c : Nat} {last : Bool}

theorem three (h : Supply x j p) : Has (view x (j-3582)) 0 3582 (stock p) := by
  have f : Has (view x (j-3582)) 0 1194 (body true (p+26)) := by
    intro i l
    have u := h.tail.tail.head i l
    rw [show j-↑(span true)-↑(span true)-↑(span true)=j-3582 by
      change j-↑(1194:Nat)-↑(1194:Nat)-↑(1194:Nat)=_;omega,
      show p+13+13=p+26 by omega] at u
    rw [view,Int.zero_add]
    exact u.symm
  have g : Has (view x (j-3582)) (0+↑(1194:Nat)) 1194 (body true (p+13)) := by
    intro i l
    rw [view,show j-3582+(0+↑(1194:Nat)+↑i)=j-↑(span true)-↑(span true)+↑i by
      rw [show span true=1194 by rfl];omega]
    exact (h.tail.head i l).symm
  have m : Has (view x (j-3582)) (0+↑(1194:Nat)+↑(1194:Nat)) 1194 (body true p) := by
    intro i l
    rw [view,show j-3582+(0+↑(1194:Nat)+↑(1194:Nat)+↑i)=j-↑(span true)+↑i by
      rw [show span true=1194 by rfl];omega]
    exact (h.head i l).symm
  exact f.append (g.append m)

theorem charged (h : Supply x j 4) (g : State.base.On x j) :
    Has (view x (j-3582)) 0 3620 active := by
  have z : Has (view x (j-3582)) (0+↑(3582:Nat)) 38 State.base.code := by
    intro i l
    rw [view,show j-3582+(0+↑(3582:Nat)+↑i)=j+↑i by omega]
    exact (g i l).symm
  exact (three h).append z

theorem at_site (x : Row) (j : Int) (e z t : Nat) (v : z+e=3421) :
    mark (run (view (frame x e) (j-3582)) t) z ↔ mark (run x (e+t)) (j-161) := by
  have h : view (frame x e) (j-3582)=view (run x e) (j-3582+↑e) := by
    funext i
    rw [view,frame,view,show j-3582+i+↑e=j-3582+↑e+i by omega]
  rw [h,view_run,run_add]
  unfold mark Strip
  simp only [view,show ∀ i : Nat,j-3582+↑e+(↑z+↑i)=j-161+↑i by intros;omega]

theorem silent (h : Supply x j 4) (l : e≤1224)
    (u : ∀ i<e,Border (frame x i) j (4+i)) : Quiet x (j-161) e := by
  intro i b
  have y := three (h.wait (t:=i) (fun s g => u s (by omega)) rfl)
  have v := compare y (z:=3421-i) (by omega)
  rw [Int.zero_add,show hit (stock (4+i)) (3421-i)=false from waiting ⟨i,by omega⟩] at v
  have g := at_site x j i (3421-i) 0 (by omega)
  rw [run,Nat.add_zero] at g
  rw [←g,v]
  decide

theorem block (h : Has (view (frame x e) (j-3582)) 0 n a)
    (q : chart r last t n a z c=true) (v : z+e=3421) (s : Quiet x (j-161) e) :
    Quiet x (j-161) (e+(24*t+r)) ∧ (last=true → mark (run x (e+(24*t+r))) (j-161)) := by
  obtain ⟨g,b⟩ := checked h q
  refine ⟨?_,fun l => (at_site _ _ _ _ _ v).mp (b l)⟩
  intro i l
  by_cases y : i<e
  · exact s i y
  have z1 := mt (at_site x j e z (i-e) v).mpr (g _ (by omega))
  rwa [Nat.add_sub_of_le (by omega)] at z1

theorem now (h : Counter x j 0) :
    Quiet x (j-161) 514 ∧ mark (run x 514) (j-161) := by
  have f := h.2.2.1
  rw [Nat.mul_zero,Ruler.origin] at f
  have g := block (x:=x) (e:=0) (j:=j) (by rw [Ruler.origin];exact charged h.1 f)
    arrive rfl (fun i l => by omega)
  exact ⟨g.1,g.2 rfl⟩

theorem pending (h : Counter x j (k+1)) : Quiet x (j-161) 2388 := by
  cases k with
  | zero =>
    have r := h.1.wait h.2.1 (q:=4) (by decide)
    exact (block (charged r h.2.2.1) passing rfl (silent h.1 (by decide) h.2.1)).1
  | succ k =>
    have e : ∀ i<1224,Border (frame x i) j (4+i) := fun i l => h.2.1 i (by omega)
    have r := h.1.wait e (q:=4) (by decide)
    exact (block (three r) later rfl (silent h.1 (by decide) e)).1

private theorem move {v : List Bool} (h : Cold (frame x e) j p v) :
    Cold (run x e) (j+↑e) p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons b v ih =>
    rw [Cold] at h ⊢
    rw [show j+↑e-↑(span b)=j-↑(span b)+↑e by omega]
    refine ⟨fun i l => ?_,ih h.2⟩
    rw [show j-↑(span b)+↑e+↑i=j-↑(span b)+↑i+↑e by omega]
    exact h.1 i l

theorem next (h : Counter x j (k+1)) : Counter (run x 2388) j k := by
  have a := h.2.go (h.1 2)
  rw [show distance (List.replicate 2 true)=2388 by rfl,
    show 4+13*(List.replicate 2 true).length=30 by rfl,
    show finish State.base (List.replicate 2 true)=State.base by rfl,
    show elapsed State.base (List.replicate 2 true)=1776 by rfl,
    show 612*(k+1)+1776=2388+612*k by omega] at a
  have s : Supply x (j-↑(2388:Nat)) 30 := by
    rw [show j-↑(2388:Nat)=j-↑(span true)-↑(span true) by
      rw [show span true=1194 by rfl];omega]
    exact h.1.tail.tail
  have y := s.wait (t:=2388) (q:=4) (fun i l => a.1 i (by omega)) (by decide)
  have g := Grid.Revisit.PhaseCounter.Wheel.move a (k:=4) (by decide)
  rw [Int.sub_add_cancel] at g
  refine ⟨fun n => ?_,g⟩
  have v := move (y n)
  rwa [Int.sub_add_cancel] at v

theorem Idle.quiet (h : Idle x j) : Quiet x (j-161) 2388 := by
  have e : ∀ i<1224,Border (frame x i) j (4+i) := fun i _ => h.2 i
  have r := h.1.wait e (q:=4) (by decide)
  exact (block (three r) later rfl (silent h.1 (by decide) e)).1

theorem Idle.next (h : Idle x j) : Idle (run x 2388) j := by
  have e (t : Nat) : Border (frame x t) (j-↑(2388:Nat)) (30+t) := by
    have w := h.1.wait (t:=t) (fun i _ => h.2 i) rfl
    have v : Cold (frame x t) j (4+t) ([true,true]++[]) := w 2
    exact (v.bottom (h.2 t)).rephase (by change (4+t+26)%34=_;omega)
  have s : Supply x (j-↑(2388:Nat)) 30 := by
    rw [show j-↑(2388:Nat)=j-↑(span true)-↑(span true) by
      rw [show span true=1194 by rfl];omega]
    exact h.1.tail.tail
  have y := s.wait (t:=2388) (q:=4) (fun i _ => e i) (by decide)
  constructor
  · intro n
    have v := move (y n)
    rwa [Int.sub_add_cancel] at v
  intro t
  obtain ⟨q,f,v⟩ := e (2388+t)
  refine ⟨q,fun i l => ?_,?_⟩
  · have b := f i l
    rw [frame,run_add,show j-↑(2388:Nat)+↑i+↑(2388+t:Nat)=j+↑i+↑t by omega] at b
    exact b
  rw [v,pair,pair,show (30+(2388+t))%34=(4+t)%34 by omega]

end Rule30.HiddenFollow.Phase.Countdown
