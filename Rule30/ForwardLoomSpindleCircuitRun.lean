import Rule30.ForwardLoomSpindleCircuitLoop

/-! After the requested number of recirculations a publishing
step exposes the exhaustion bit on site 7. A single fixed loader
feeds that bit and the surviving operand into the final NAND. -/
namespace Rule30.ForwardLoom.Spindle.Circuit
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)
open Bobbin (source stride)
open Bobbin.Logic (pair)

def control (n : Nat) : Feed := fun k =>
  if k<7*steps n then supplyAt (finish n) k else Nand.control (k-7*steps n)
def Run (x : Row) (n : Nat) (s : Slots) := Aligned x (control n) 0 (code s)

variable {x y : Row} {s : Slots} {k n j : Nat}

theorem repeats (n : Nat) : Repeats (control n) (7*steps n+14) 7 := by
  refine ⟨by decide,fun j l => ?_⟩
  rw [control,control,if_neg (by omega),if_neg (by omega),
      show j+7-7*steps n=j-7*steps n+7 by omega,Nand.repeats.2 _ (by omega)]

theorem before (s : Slots) (l : j≤7*steps n) :
    state (control n) 0 (code s) j=state (supplyAt (finish n)) 0 (code s) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [state,state,ih (by omega),control,if_pos (by omega)]

theorem Run.atBlock (g : Run x n s) (l : k≤steps n) :
    Aligned (run x (stride*k)) (control n) (7*k) (code (eval (finish n) s k)) := by
  have h := Aligned.after g (7*k)
  rwa [orbit,Nat.zero_add,before _ (by omega),computed,
    show period*(7*k)=stride*k by unfold period stride;omega] at h

theorem Run.read (g : Run x n s) (l : k≤steps n) :
    observe x k=eval (finish n) s k := Nand.output (g.atBlock l)

theorem Run.stage (g : Run x n s) (l : k≤n) :
    observe x (7*k)=Circuit.stage s k := by
  rw [g.read (by unfold steps;omega),earlier _ (by omega),repeated]

theorem Run.tape (g : Run x n s) (l : k≤n) (r : Fin 7) :
    let v := observe x (7*k)
    let w := observe x (7*k+r.val)
    w.c=v.c ∧ queue r.val w=line source (pair v.a v.b) (5*r.val) := by
  simp only [g.stage l,g.read (show 7*k+r.val≤steps n by unfold steps;omega)]
  by_cases u : k=n
  · subst k
    rw [later]
    exact lookup true _ _
  rw [earlier _ (by omega),within _ _ (by omega)]
  exact lookup false _ _

theorem Run.generated (g : Run x n s) (l : k≤n) :
    let v := observe x (7*k)
    observe x (7*k+1)=⟨v.b,!v.a,v.c⟩ ∧ observe x (7*k+2)=⟨!v.a,!v.b,v.c⟩ := by
  simp only [g.stage l,g.read (show 7*k+1≤steps n by unfold steps;omega),
    g.read (show 7*k+2≤steps n by unfold steps;omega)]
  by_cases u : k=n
  · subst k
    rw [later,later]
    exact held true _
  rw [earlier _ (by omega),earlier _ (by omega),within _ _ (by omega),within _ _ (by omega)]
  exact held false _

theorem Run.output (g : Run x n s) (l : k≤n) :
    let v := observe x (7*k)
    (observe x (7*k+7)).c=nand v.a v.b ∧
      ((observe x (7*k+7)).c=true ↔ line source (pair v.a v.b) 35=[]) := by
  simp only [g.stage l,g.read (show 7*k+7≤steps n by unfold steps;omega)]
  by_cases u : k=n
  · subst k
    rw [later,(done _).2.1]
    exact ⟨rfl,vacant _⟩
  rw [earlier _ (by omega),within _ _ (by omega),(done _).1]
  exact ⟨rfl,vacant _⟩

theorem Run.join (g : Run x n s) (l : k<n) :
    let v := observe x (7*k)
    let e := (observe x (7*k+7)).c
    observe x (7*(k+1))=⟨e,v.c,e⟩ := by
  rw [g.stage (by omega),g.stage (by omega),(g.output (by omega)).1,g.stage (by omega)]
  rfl

theorem Run.reaches (g : Run x n s) :
    Nand.Loaded (run x (stride*steps n)) (nand (Circuit.stage s n).a (Circuit.stage s n).b) (Circuit.stage s n).c := by
  have h := Seven.rebased (g.atBlock (Nat.le_refl _))
  have e : Seven.shifted (control n) (7*steps n)=Nand.control := by
    funext j
    rw [Seven.shifted,control,if_neg (by omega),Nat.add_sub_cancel_left]
  rwa [e,ready] at h

theorem Run.actual (g : Run x n s) :
    Nand.Loaded (run x (stride*steps n)) (run x (stride*(7*n+7)) 7) (run x (stride*(7*n)) 7) := by
  have e (j : Nat) : run x (stride*j) 7=(observe x j).c := rfl
  rw [e,e]
  rw [(g.output (Nat.le_refl _)).1,g.stage (Nat.le_refl _)]
  exact g.reaches

theorem Run.early (g : Run x n s) (l : k<stride*steps n) :
    ¬found x k ∧ ¬detector.fires (run x k) := by
  have h : ¬found x k := by
    intro u
    obtain ⟨j,e,w⟩ := (Aligned.decode g k).mp u
    have z : j<7*steps n := by unfold anchor period at e;unfold stride at l;omega
    rw [control,if_pos z] at w
    exact (Nat.ne_of_lt (quiet _ _)) w.1
  exact ⟨h,fun u => h (confirmed u)⟩

end Rule30.ForwardLoom.Spindle.Circuit
