import Rule30.ForwardLoomBraidBell110LinkContacts

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

/-! Replace any eastern data at the physical rewrite tick. The first
receiver, the command support and the detector up to the next contact
remain intact outside the data port. -/

open Rotor.Front.Pair.Compass (Lane)
def before := run (seed true) 2878
def Retained (x : Row) := ∀i : Int,i< -702 → x i=before i
def reference := Ruler.frame (extension (active (seed true))) 1873
def patched (x : Row) : Row := fun j => if j< -8228 then reference j else x (1055+j)

variable {x : Row} {i : Int} {t : Nat}

theorem actualBefore (j : Int) : Ruler.frame (active (seed true)) 1873 j=before (1055+j) := by
  rw [Ruler.frame,active,view_run,←run_add,view,before]
  congr 1 <;> omega

theorem patchedBefore : patched before=reference := by
  funext j
  rw [patched]
  split
  · rfl
  rw [←actualBefore,extended _ _ _ (by omega)]
  rfl

theorem original : Retained before := fun _ _ => rfl

theorem Retained.lower (h : Retained x) (l : i< -1757) : patched x i=reference i := by
  rw [←patchedBefore,patched,patched]
  split
  · rfl
  exact h _ (by omega)

theorem Retained.begin (h : Retained x) :
    Lane .right (Ruler.frame (patched x) 7) 1979 (-1776) := by
  have r := ((begins true).full.begins.right 153).1
  rw [←Ruler.add] at r
  have z : Lane .right (Ruler.frame reference 7) 1979 (-1776) := by
    rw [reference,←Ruler.add]
    exact r
  have e (j : Int) (l : j≤ -1772) :
      Ruler.frame (patched x) 7 j=Ruler.frame reference 7 j := by
    apply light_cone
    intro k _ u
    exact h.lower (by omega)
  refine ⟨z.1,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro k l
    change k<5 at l
    rw [e _ (by omega)]
    exact z.2.1.1 k l
  intro j l
  rw [e j (by omega)]
  exact z.2.2 j l

theorem Retained.border (h : Retained x) (l : t≤7177)
    (a : i≤ -8227 ∨ i≤ -1933-↑t) :
    Ruler.frame (patched x) t i=Ruler.frame (patched before) t i := by
  by_cases b : t<7
  · apply light_cone
    intro j _ u
    rw [h.lower (by omega),patchedBefore]
  let u := t-7
  rw [show t=7+u by unfold u;omega,Ruler.add,Ruler.add]
  by_cases c : u<7170
  · let k := u/10+1
    have v : u<10*k := by unfold k;omega
    have w : i< -1776-9*↑k+3 := by unfold k u;omega
    rw [Ivy.secure h.begin k u v i w,Ivy.secure original.begin k u v i w]
  have e : u=10*717 := by unfold u;omega
  rw [e,Ivy.reached (h.begin.right 717).1 i (by omega),Ivy.reached (original.begin.right 717).1 i (by omega)]

theorem Retained.tip (h : Retained x) (a : i≤ -8225) :
    Ruler.frame (patched x) 7177 i=Ruler.frame (patched before) 7177 i := by
  rw [show 7177=7+10*717 by decide,Ruler.add,Ruler.add,
    Ivy.reached (h.begin.right 717).1 i (by omega),Ivy.reached (original.begin.right 717).1 i (by omega)]

theorem upperPatch (x : Row) (t : Nat) (i : Int) (a : -8228≤i) :
    Ruler.frame (patched x) t i=run x t (1055+i+↑t) := by
  have m : ∀j : Int,j≥ -8228 → patched x j=view x 1055 j := by
    intro j v
    rw [patched,if_neg (by omega),view]
  rw [Ruler.same m t _ a,Ruler.frame,view_run,view,Int.add_assoc]

theorem Retained.below (h : Retained x) (l : t≤7177) (a : i≤ -8227) :
    run x t (1055+i+↑t)=run before t (1055+i+↑t) := by
  induction t generalizing i with
  | zero => rw [run,run];exact h (1055+i+↑(0:Nat)) (by omega)
  | succ t ih =>
    by_cases b : i≥ -8228
    · rw [←upperPatch _ _ _ b,←upperPatch before _ _ b]
      exact h.border l (.inl a)
    rw [run,run,Rule30.step,Rule30.step,
      show (1055:Int)+i+↑(t+1:Nat)-1=1055+i+↑t by omega,
      show (1055:Int)+i+↑(t+1:Nat)=1055+(i+1)+↑t by omega,
      show (1055:Int)+(i+1)+↑t+1=1055+(i+2)+↑t by omega,
      ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
