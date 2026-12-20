import Rule30.HiddenFollowWanderDark

/-!
A plate can already have admitted an active wave when a stationary
detector crosses its western part. The first 2,701 ticks of the
isolated unary plate suffice to prove protection of that diagonal.
-/
namespace Rule30.HiddenFollow.Phase.Wander
open HiddenTile.Fir (view)
open Grid.Revisit.PhaseCounter.Delay.Scan
open Unary (Op)
open Ruler (frame)
open Tally (mark Placed Section)
open Packet (Has)
open Bridge (Arrival)

variable {x y : Row} {i j : Int} {s : State} {p t u z : Nat} {a : Cmd} {b : Op}

theorem prove_step (h : Arrival x j p s t) (w : Placed x j p (code [a])) :
    ∃o r,Arrival x (j-↑a.space) (p+a.phase) o r ∧ Tap.value o=a.apply (Tap.value s) ∧
      r+mark o=t+mark s+a.ticks (Tap.value s) := by
  cases a with
  | bare =>
    have c := Section.pass (a:=.sample) w.1 h rfl
    refine ⟨_,_,c,?_,?_⟩
    · cases s <;> rfl
    rw [Nat.add_assoc,Nat.add_assoc]
    congr 1
    cases s <;> rfl
  | op b =>
    have c := Section.pass (a:=.sample) w.1 h rfl
    have e := Section.pass (a:=.panel b) w.2.1 c (by cases s <;> rfl)
    rw [show j-↑Section.sample.size-↑(Section.panel b).size=j-↑(Cmd.op b).space by
      change j-↑(1194:Nat)-↑(3789:Nat)=j-↑(4983:Nat);omega,
      show p+Section.sample.advance+(Section.panel b).advance=p+(Cmd.op b).phase by
        change p+13+19=p+32;omega] at e
    refine ⟨_,_,e,?_,?_⟩
    · cases s <;> cases b <;> rfl
    simp only [Nat.add_assoc]
    congr 1
    cases s <;> cases b <;> rfl

theorem protect (h : Arrival x j p s t) (w : Placed x j p (code [.op b]))
    (l : z<3789) (q : z+u≤t+mark s+3083) :
    frame x u (j-4983+↑z)=(Unary.body b (p+13+u)).testBit z := by
  let r := t+mark s+383
  have g : ∀n,n≤r → Unary.Panel (frame x n) (j-1194) (p+13+n) b := by
    intro n f
    have a := Section.pass (a:=.sample) w.1 h rfl
    have c : mark s+383≤Section.sample.cost s := by cases s <;> decide
    exact Section.On.wait (a:=.panel b) w.2.1 (t:=n) (fun i y => a.1 i (by unfold r at f;omega))
  by_cases early : u≤r
  · rw [show j-4983=j-1194-3789 by omega]
    exact g _ early z l
  have e : (p+13+r)%34=30 := by
    have := h.2.2
    have y : s.phase+mark s=518 := by cases s <;> decide
    unfold r
    omega
  let v := view (frame x r) (j-4983)
  have a : Has v 0 3789 (Unary.body b 30) := by
    intro i l
    have s := g r (Nat.le_refl _) i l
    rw [Unary.body,e] at s
    unfold v
    rw [view,Int.zero_add,show j-4983=j-1194-3789 by omega]
    exact s.symm
  have c : Safe v (horizon b) (horizon b) (.panel b) := by
    cases b with
    | hold => exact certificate a hold
    | invert => exact certificate a invert
    | zero => exact certificate a zero
    | one => exact certificate a Grid.Revisit.PhaseCounter.Delay.Scan.one
  have f := shield c (t:=u-r) (by unfold horizon r;omega) z (by unfold horizon r;omega)
  unfold v at f
  rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le (by omega),view] at f
  rw [f,Unary.body,Unary.body,show (30+(u-r))%34=(p+13+u)%34 by omega]

theorem clear (h : Arrival x j p s t) (w : Placed x j p (code [a]))
    (g : Placed y j (p+u) (code [a])) (l : j-↑a.space≤i) (e : i<j)
    (q : i+↑u+659≤j-↑a.space+↑t+↑(mark s)+↑(a.ticks (Tap.value s))) :
    frame x u i=y i := by
  by_cases f : i<j-1194
  · cases a with
    | bare => rw [show Cmd.bare.space=1194 by rfl] at l;omega
    | op b =>
      rw [show (Cmd.op b).space=4983 by rfl] at l q
      rw [show (Cmd.op b).ticks (Tap.value s)=3742 by rfl] at q
      let z := (i-(j-4983)).toNat
      have m : z<3789 := by unfold z;omega
      have y0 : Unary.Panel y (j-1194) (p+u+13) b := g.2.1
      rw [show i=j-4983+↑z by unfold z;omega,protect h w m (by unfold z;omega),
        show j-4983=j-1194-3789 by omega,show p+13+u=p+u+13 by omega,y0 z m]
  let z := (i-(j-1194)).toNat
  have m : z<span true := by change z<1194;unfold z;omega
  have a1 : mark s+a.ticks (Tap.value s)+1194≤a.space+s.cost true+514 := by
    cases a with
    | bare => cases s <;> decide
    | op b => cases b <;> cases s <;> decide
  have x0 : Unary.Read x j p := w.1
  have y0 : Unary.Read y j (p+u) := g.1
  rw [show i=j-↑(span true)+↑z by rw [show span true=1194 by rfl];unfold z;omega,
    Path.protected_plate (b:=true) h x0 m (by unfold z;omega),show (↑(span true):Int)=1194 by rfl,y0 z m]

end Rule30.HiddenFollow.Phase.Wander
