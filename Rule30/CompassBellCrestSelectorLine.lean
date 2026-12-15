import Rule30.CompassBellCrestSelectorCycle

/-!
A zero contributes 435 ticks and a one contributes 452 ticks.
Both occupy exactly 510 sites and present the same idle phase.
The shorter and longer exposures therefore exchange the two
states of the receiver without changing the installed layout.
-/
namespace Rule30.HiddenTile.Selector
open Ruler (frame)
open Pace (Piece width ticks offset Installed)
open Pace.Piece

def slot (c : Bool) : List Piece :=
  if c then List.replicate 8 short++[middle] else List.replicate 5 long

def line : List Bool → List Piece
  | [] => []
  | c::w => slot c++line w

def phase (n : Nat) := (34-(68+435*n)%34)%34
def arrival (w : List Bool) := 68+435*w.length+17*w.count true
def pick (w : List Bool) := decide (w.count true%2=1)
def top (j : Int) (n : Nat) := j+30+↑(510*n)

theorem sizes (c : Bool) : width (slot c)=510 ∧
    ticks (slot c)=435+17*c.toNat ∧ offset (slot c)%17=7 := by cases c <;> decide

theorem widthLine (w : List Bool) : width (line w)=510*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [line,Pace.width_append,(sizes c).1,ih,List.length_cons];omega

theorem timeLine (w : List Bool) : 68+ticks (line w)=arrival w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [line,Pace.ticks_append,(sizes c).2.1,arrival,List.length_cons,List.count_cons]
    unfold arrival at ih
    cases c <;> simp <;> omega

theorem offsetLine (w : List Bool) : offset (line w)%17=phase w.length%17 := by
  have := Pace.complete (line w)
  have z := timeLine w
  unfold phase arrival at *
  omega

theorem chooser (w : List Bool) : (phase w.length+arrival w)%34=17*(pick w).toNat := by
  unfold phase arrival pick
  by_cases g : w.count true%2=1
  · rw [decide_eq_true g];simp only [Bool.toNat_true];omega
  rw [decide_eq_false g];simp only [Bool.toNat_false];omega

def Loaded (x : Row) (j : Int) (a b : Bool) (w : List Bool) :=
  Strip x j 30 (layer a b (phase w.length)) ∧ Installed x (top j w.length) (line w)

variable {x : Row} {j : Int} {a b : Bool} {w : List Bool}

theorem joinPoint (w : List Bool) (j : Int) : top j w.length-↑(width (line w))=j+30 := by
  rw [top,widthLine];omega

theorem Loaded.wait (h : Loaded x j a b w) :
    Waiting x j (phase w.length) (arrival w) := by
  intro t l
  rw [←joinPoint w j]
  have q := offsetLine w
  by_cases s : t<68
  · obtain ⟨c,g⟩ := h.2.approach t (by omega)
    obtain ⟨r,p⟩ := guard false ⟨t,s⟩
    have u := Difference.bottom c (g.trim r p)
    rw [clock,show (phase w.length+t)%17=(t+offset (line w))%17 by omega]
    exact u
  have u := Difference.active h.2.wake (t:=t-68) (by have := timeLine w;omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega,clock,
    show (t-68+offset (line w))%17=(phase w.length+t)%17 by omega] at u
  exact u

theorem Loaded.contact (h : Loaded x j a b w) :
    Contact (frame x (arrival w)) j a b (pick w) := by
  apply selected h.1 h.wait (chooser w)
  have u : Installed x (top j w.length) (line w++[]) := by rw [List.append_nil];exact h.2
  have z := u.travel.2
  rw [timeLine,joinPoint] at z
  exact z

theorem Loaded.physical (h : Loaded x j a b w) :
    Contact (run x (arrival w)) (j+↑(arrival w)) a b (pick w) := by
  obtain ⟨u,i,l,g⟩ := h.contact
  refine ⟨?_,i,l,?_⟩
  · intro k hk
    rw [show j+↑(arrival w)+↑k=j+↑k+↑(arrival w) by omega]
    exact u k hk
  intro k hk
  rw [show j+↑(arrival w)+30+↑k=j+30+↑k+↑(arrival w) by omega]
  exact g k hk

theorem Loaded.answer (h : Loaded x j a b w) :
    run x (arrival w+31) (j+↑(arrival w)+31)=action a b (pick w) := by
  rw [run_add];exact h.physical.answer

end Rule30.HiddenTile.Selector
