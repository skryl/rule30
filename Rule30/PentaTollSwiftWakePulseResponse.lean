import Rule30.PentaTollSwiftWakePulseBeat

/-!
Delete a single pulse on the moving path. At every later
repetition from the second onward the four-cell detector
changes its answer precisely for a falling edge. This is an
isolated dependence test on two full Rule 30 orbits.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier ZeroReturn Ring
set_option Elab.async false
set_option maxHeartbeats 2300000

def changed (x : Row) (d t : Nat) := invert (run (move x d) t) (path t-2)
def compare (x : Row) (d t u : Nat) := beat (run (changed x d t) u) (t+u)

variable {x : Row} {c : State} (b : Bank x c) {d i t u : Nat}

theorem shifted (g : Budget c) (a : Visit b d i t) :
    changed x d t=move (drop (ray x t) (b.cell i).site) (↑d-↑t) := by
  funext j
  have e := locate (j:=(d:Int)+(b.cell i).site) (t:=t) (by have := (early b g d i).1;omega) a.1 a.2
  rw [changed,invert,e,move,drop,invert,ray,shift]
  simp only [show (j=↑d+(b.cell i).site-↑t-2) ↔ j-(↑d-↑t)=(b.cell i).site-2 by omega,
    show j-(↑d-↑t)-↑t=j-↑d by omega]

theorem after (g : Budget c) (a : Visit b d i t) (h : Visit b d i (t+u)) (j : Int) :
    run (changed x d t) u (path (t+u)-j)=ray (drop (ray x t) (b.cell i).site) u ((b.cell i).site-j) := by
  have e := locate (j:=(d:Int)+(b.cell i).site) (t:=t+u) (by have := (early b g d i).1;omega) h.1 h.2
  rw [shifted b g a,e,shift,ray,
    show ↑d+(b.cell i).site-↑(t+u:Nat)-j-(↑d-↑t)=(b.cell i).site-j-↑u by omega]

theorem clear (l : (b.cell i).tick≤t) (p : b.drive i t=true) (r : gap i<u) :
    Agree ((b.cell i).site-1)
      (ray (drop (ray x t) (b.cell i).site) u) (ray x (t+u)) := by
  have e : ray (ray x t) (gap i) ((b.cell i).site-2)=true := by
    rw [←Carrier.add]
    exact (b.same _ _ l).trans p
  have z := (pulse b l p).reset (show 1≤gap i from Nat.mul_pos (by decide) (Nat.two_pow_pos _)) e
  have a := z.after (u-(gap i+1))
  rwa [←Carrier.add,←Carrier.add,Nat.add_sub_of_le r,←Carrier.add] at a

theorem answer (g : Budget c) (a : Visit b d i t) (p : b.drive i t=true)
    (h : Visit b d i (t+u)) (q : b.drive i (t+u)=true) (r : gap i<u) :
    compare x d t u ↔ (visible x d (t+u) ↔ b.read i t=false) := by
  have v := (early b g d i).2
  have l : (b.cell i).tick≤t := by unfold ready at v;have := a.1;omega
  have f := clear b l p r
  have z : ray x (t+u) ((b.cell i).site-1)=false := (b.exact _).1.1 _ (by omega)
  have y := after b g a h 0
  simp only [Int.sub_zero] at y
  have gp : 0<gap i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have m := ((pulse b l p).memory (show 2≤u by omega)).1
  rw [←Carrier.add] at m
  rw [compare,beat,after b g a h 2,after b g a h 1,y,after b g a h 8,m,
    f _ (by omega),f _ (by omega),f _ (by omega),z,observation b g h,q]
  rw [show ray x (t+u) ((b.cell i).site-2)=true from q]
  change true=true ∧ false=false ∧
    (b.read i (t+u) ^^ b.read i t)≠ray x (t+u) ((b.cell i).site-8) ↔ _
  cases b.read i (t+u) <;> cases b.read i t <;> cases ray x (t+u) ((b.cell i).site-8) <;> decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
