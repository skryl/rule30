import Rule30.DoubleLiveLadderEdit

/-!
After the quiet clock takes over, an intervention sufficiently
far to its right cannot trigger a spurious stop. Both alternatives
at the empty-X write therefore remain valid simulation states.
-/
namespace Rule30.Two.Ladder
open Ruler (frame add)
open LiveCycle (view Quiet)
open LiveCycle.Relay (flipped translate)
open Double.Live (detector detector_probe)
open Quick.Decade (clock)

variable {x y : Row} {r : Nat → Int} {a : Int} {i j n t k u : Nat}

private theorem low (n : Nat) : clock n=false ↔ n%10=9 := by
  have h : ∀ k : Fin 10, (511:Nat).testBit k.val=false ↔ k.val=9 := by decide
  exact h ⟨n%10,by omega⟩

private theorem before (a : endTime i j≤t) (l : 9≤u)
    (z : run (install i j) (t+u) 0=false) :
    ∀ v<9, run (install i j) (t+(u-9+v)) 0=true := by
  rw [emit,line,if_neg (by omega),low] at z
  intro v b
  rw [emit,line,if_neg (by omega)]
  exact (show ∀ b : Bool, b≠false → b=true by decide) _ (by rw [ne_eq,low];omega)

private theorem agreement (a : endTime i j≤t) (h : ∀ k≤11, y k=run (install i j) t k) (u : Nat) :
    ∀ k≤0, run y u k=run (install i j) (t+u) k := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro k b
    by_cases l : u≤9
    · rw [run_add]
      exact light_cone (fun j _ c => h j (by omega))
    cases u with
    | zero => omega
    | succ u =>
      have e (p : Int) (g : p≤0) := ih u (by omega) p g
      rw [Nat.add_succ t u,run,run,Rule30.step,Rule30.step,localRule,localRule,e _ (by omega),e _ b]
      by_cases q : k<0
      · rw [e _ (by omega)]
      have eq : k=0 := by omega
      subst k
      cases z : run (install i j) (t+u) 0 with
      | true => simp
      | false =>
        have g := before a (u:=u) (by omega) z
        have m := Center.reset (x:=y) (i:=0) (u-9) (fun v p =>
          (ih (u-9+v) (by omega) 0 (by omega)).trans (g _ p))
        have w := Center.reset (x:=install i j) (i:=0) (t+(u-9))
          (fun v p => by rw [Nat.add_assoc];exact g _ p)
        rw [show u-9+9=u by omega] at m
        rw [show t+(u-9)+9=t+u by omega] at w
        rw [m.1,w.1]

theorem quiet_late (a : endTime i j≤t) (h : ∀ k≤11, y k=run (install i j) t k) : Quiet y := by
  intro u hit
  by_cases l : u<9
  · have e (k : Int) (_ : -64≤k) (b : k≤2) : run y u k=run (install i j) (t+u) k := by
      rw [run_add]
      exact light_cone (fun j _ c => h j (by omega))
    have w := (fires i j (t+u)).mp ((sheared e).mp hit)
    unfold endTime at a
    unfold LiveCycle.delay Transfer.last at w
    omega
  obtain ⟨b,c,_⟩ := detector_probe hit
  rw [agreement a h _ _ (by omega)] at b
  have g := before a (u:=u) (by omega) b
  have e := Center.reset (x:=y) (i:=0) (u-9) (fun v p =>
    (agreement a h _ 0 (by omega)).trans (g _ p))
  rw [show u-9+9=u by omega,Int.zero_add,Int.zero_add,c] at e
  exact Bool.noConfusion e.2

def redirect (x : Row) (t : Nat) (a : Int) :=
  LiveCycle.Relay.flip (run x (t+310)) (↑(t+310:Nat)+a)

theorem viewed (x : Row) (t : Nat) (a : Int) :
    view (redirect x t a) ↑(t+310:Nat)=LiveCycle.Relay.flip (beat (frame x t) 1) a := by
  funext k
  rw [redirect,view,LiveCycle.Relay.flip,LiveCycle.Relay.flip,beat,←add,←align,view,
    Nat.mul_one]
  simp

theorem Window.redirected (h : Window r (frame (install i j) t) k n true 0)
    (a : endTime i j≤t+310) (l : 11<↑(t+310:Nat)+r k) :
    let d := gap k n
    let y := redirect (install i j) t (r k)
    let z := run (install i j) (t+310*d)
    let m := view (run y (310*(d-1))) ↑(t+310*d:Nat)
    Quiet y ∧ Rightmost m (view z ↑(t+310*d:Nat)) (r k) ∧
      Rel ⟨.back false,0,n⟩ z ∧
      ∃ w, w<2^(n+1) ∧ Rel ⟨.drain,n,0⟩ (run y (310*((d-1)+P (k+1)*w))) := by
  have b := h.short
  unfold high at b
  have p : 1<gap k n := by unfold gap;omega
  have f := tail i j
  rw [←encoded] at f
  obtain ⟨g,e,_,_,q,_,_,w,u,h'⟩ := h.edit f
  have z : Quiet (redirect (install i j) t (r k)) := by
    apply quiet_late a
    intro v c
    rw [redirect,LiveCycle.Relay.flip,decide_eq_false (by omega),Bool.xor_false]
  have old : Quiet (run (install i j) (t+310*gap k n)) := by
    intro v
    rw [←run_add,fires]
    unfold endTime at a
    unfold LiveCycle.delay Transfer.last
    omega
  have eq : view (run (redirect (install i j) t (r k)) (310*(gap k n-1)))
      ↑(t+310*gap k n:Nat)=changed (frame (install i j) t) (r k) k n := by
    rw [show (↑(t+310*gap k n:Nat):Int)=↑(t+310:Nat)+↑(310*(gap k n-1):Nat) by omega,
      translate,viewed];rfl
  have ez : view (run (install i j) (t+310*gap k n)) ↑(t+310*gap k n:Nat)=
      beat (frame (install i j) t) (gap k n) := by rw [align,add];rfl
  dsimp only
  refine ⟨z,by rw [eq,ez];exact e,?_,w,u,?_⟩
  · rw [←ez] at g
    rw [←start_Y,←g.readback]
    exact .move ⟨_,_,_,g⟩ old
  rw [←eq,←moving] at h'
  rw [Nat.mul_add,run_add,←start_X,←h'.readback]
  exact .move ⟨_,_,_,h'⟩ ((z.after _).after _)

end Rule30.Two.Ladder
