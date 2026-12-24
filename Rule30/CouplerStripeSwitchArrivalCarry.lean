import Rule30.CouplerStripeSwitchArrivalLaunch
import Rule30.CouplerStripeSwitchArrivalAcross
import Rule30.CouplerStripeSwitchArrivalResult

/-! At equal positive ranks two different winning programs force
different writes even if all the other packets and both observation
phases are different. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Triple (code port field)
open Tower (pos settles span Changes)
open Quartet (reg delta Responds Varies)
open Quartet.Signal (Prefix echo checked ranked recurring isolate)

variable {a b : Program} {m q : Input} {n j : Nat} {d e : Bool}
    {k s t u : Nat} {i l : Int}

theorem Leading.align (h : Leading a n m d) (g : Leading b j q e)
    (r : mark n m d≤i) (z : mark j q e≤l)
    (p : Prefix (sheet a) (sheet b) s t i l u) : code m=code q := by
  have w := h.live.clock.distance g.live.clock r z p
  have f := p.west (mark n m d) r
  have y := p.west (mark n m d-1) (by omega)
  rw [show l+(mark n m d-i)=mark j q e by omega] at f
  rw [show l+(mark n m d-1-i)=mark j q e-1 by omega] at y
  apply Triple.aligned (i:=port m) (j:=port q) (s:=phase d+s) (t:=phase e+t)
    (d:=u) (Int.le_refl _) (Int.le_refl _)
  have v := (Triple.range m).2
  have c := (Triple.range q).2
  constructor
  · intro b l
    rw [h.center _ v,g.center _ c]
    exact f b l
  intro r z
  rw [h.center _ (by omega),g.center _ (by omega),
    show ↑(origin n d)+(port m-1)=mark n m d-1 by unfold mark;omega,
    show ↑(origin j e)+(port q-1)=mark j q e-1 by unfold mark;omega]
  exact y r z

def tap (a : Program) (n : Nat) (m : Input) (d : Bool) (k : Nat) :=
  pos (sheet a) (mark n m d) k

def setup (a : Program) (n : Nat) (m : Input) (d : Bool) (k : Nat) :=
  settles (sheet a) (mark n m d) k

def track (a : Program) (n : Nat) (m : Input) (d : Bool) (k s : Nat) :=
  reg (sheet a) (tap a n m d k) s

theorem Leading.respond (h : Leading a n m d) (g : Leading b j q e)
    (z : code m≠code q) (p : 0<k) (f : setup a n m d k≤s+u) (r : setup b j q e k≤t+u) :
    Responds (track a n m d k s) (track b j q e k t) u (2*span k) := by
  have v := h.live.engine p
  have w := g.live.engine p
  have y : Varies (track a n m d k s) (track b j q e k t) := by
    intro c r1 stable
    apply z
    apply h.align g (s:=s) (t:=t) (u:=u+c) (h.live.reaches k) (g.live.reaches k)
    unfold setup settles at f r
    exact echo checked ranked v w (by omega) (by omega) r1 (fun i l => stable i (by omega))
  exact y.responds (recurring v f) (recurring w r) (Nat.mul_pos (by decide) (Tower.positive _))

theorem Leading.differ (h : Leading a n m d) (g : Leading b j q e)
    (z : code m≠code q) (p : 0<k) (f : setup a n m d k≤s+u) (r : setup b j q e k≤t+u) :
    Changes (sheet a) (sheet b) (tap a n m d k) (tap b j q e k) s t u (2*span k) :=
  Tower.changes (h.respond g z p f r)

theorem Leading.identify (h : Leading a n m d) (g : Leading b j q e)
    (p : 0<k) (f : setup a n m d k≤s) (r : setup b j q e k≤t)
    (same : (∀v,v<2*span k → track a n m d k s v=track b j q e k t v) ∨
      (∀v,v<2*span k → delta (track a n m d k s) v=delta (track b j q e k t) v)) :
    code m=code q := by
  apply Classical.byContradiction
  intro v
  have w := h.respond g v p (s:=s) (t:=t) (u:=0) f r
  obtain ⟨⟨i,_,l,x⟩,⟨j,_,z,c⟩⟩ := isolate w 0 (Nat.le_refl _)
  exact same.elim (fun a => x (a i (by omega))) (fun a => c (a j (by omega)))

end Rule30.WriteChain.Switch.Arrival
