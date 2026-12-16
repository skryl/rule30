import Rule30.PentaTollEastStrikeGridFifoDrain

/-! A clocked path with a two-tap detector. The listener reads one
cell per tick. The test for 10 at lag 524288 has no phase condition.
The path moves between three sites on a fixed periodic schedule.
Its large jumps are allowed. The stationary detector remains available
if only a fixed site or a speed-limited listener is permitted. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Sweep
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has)
open HiddenTile.Fir (view)
open Two.Feedback.Control
open Two.Feedback.Five (Held)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 650

/-- Two comparisons on the twenty low bits of time. -/
def site (t : Nat) : Int :=
  if t%1048576=593844 then -8 else if t%1048576=69556 then -17 else -524288

def read (x : Row) (t : Nat) := run x t (site t)
def hit (x : Row) (t : Nat) := read x t=true ∧ read x (t+524288)=false

def Returns (x : Row) :=
  ∀k,LeftEq (run x (524288*k)) (run x (524288*(k+1)))

variable {x y : Row} {t k : Nat} {i : Quint.Label}

theorem periodic (t : Nat) : site (t+1048576)=site t := by
  simp [site]

theorem west (c : Controller Unit) (h : ∀k,LeftEq (run x (524288*k)) (c.supply program k)) :
    Returns x := by
  intro k j l
  have q : c.supply program (k+1)=c.supply program k :=
    c.shared (n:=k) (r:=1) ⟨by decide,fun _ _ => rfl⟩
  rw [h k j l,h (k+1) j l,q]

theorem shield (h : Returns x) (t : Nat) :
    run x t (-524288)=run x (t+524288) (-524288) := by
  let k := t/524288
  let d := t%524288
  have e : run (run x (524288*k)) d (-524288)=run (run x (524288*(k+1))) d (-524288) := by
    apply light_cone
    intro j _ u
    exact h k j (by unfold d at u;omega)
  rw [←run_add,←run_add,show 524288*k+d=t by unfold k d;omega,
    show 524288*(k+1)+d=t+524288 by unfold k d;omega] at e
  exact e

/-- A forced low nine cells west of the pin on every launch. -/
theorem quiet (h : Quint.Loaded x y i) : run x 19 (-17)=false := by
  have a := h.middle
  rw [Dense.load,Dense.load] at a
  obtain ⟨f,_⟩ := Routing.Op.readied (Dense.shielded Quint.guards.2) a.base
  have z : Has (Recurrent.frame x 1) (-19) 19 286418 := f
  have b := z.after (m:=7) 6 (by decide) 2 (by decide)
  have u : Recurrent.frame x 1=view (run x 13) (-6) := by
    funext j
    rw [Recurrent.frame,view]
    congr 1 <;> omega
  rw [u,Fir.view_run,view,←run_add] at b
  exact b.symm.trans (by decide)

theorem locate (h : Returns x) (q : ∀k,run x (524288*k+69556) (-17)=false) (t : Nat) :
    hit x t ↔ ∃n,t=1048576*n+593844 ∧ run x t (-8)=true := by
  unfold hit read site
  by_cases a : t%1048576=593844
  · rw [if_pos a,if_neg (by omega : ¬(t+524288)%1048576=593844),
      if_pos (by omega : (t+524288)%1048576=69556)]
    have z : run x (t+524288) (-17)=false := by
      rw [show t+524288=524288*(2*(t/1048576)+2)+69556 by omega]
      exact q _
    exact ⟨fun p => ⟨t/1048576,by omega,p.1⟩,fun ⟨_,_,p⟩ => ⟨p,z⟩⟩
  refine iff_of_false ?_ (by rintro ⟨n,l,_⟩;omega)
  rw [if_neg a]
  by_cases b : t%1048576=69556
  · rw [if_pos b]
    intro p
    have z := p.1
    rw [show t=524288*(2*(t/1048576))+69556 by omega,q] at z
    exact Bool.false_ne_true z
  rw [if_neg b,if_neg (by omega : ¬(t+524288)%1048576=593844),
    if_neg (by omega : ¬(t+524288)%1048576=69556),shield h t]
  exact fun p => Bool.false_ne_true (p.2.symm.trans p.1)

theorem returns (u : List Bool) : Returns (Drain.install.row u) :=
  west Drain.controller (fun k => (Drain.runs (Drain.seed u) k).base)

theorem guard (u : List Bool) (k : Nat) :
    run (Drain.install.row u) (524288*k+69556) (-17)=false := by
  let x := Drain.install.row u
  let y := Drain.supply (k+1)
  have r := Drain.runs (Drain.seed u) k
  have s : Held (run x (524288*k)) (Drain.load y) (Bell.packet (held x k)) :=
    ⟨r.base.trans (Drain.controller.assembled program k),r.data⟩
  have a := Drain.read (i:=held x k) (y:=Drain.path (finish y)) s
  rw [run_add,show 69556=69537+19 by decide,run_add]
  exact quiet (y:=target (Strike.pack Drain.front (marker (Strike.pack Drain.back (finish y))))) a

theorem pulse (u : List Bool) (t : Nat) :
    hit (Drain.install.row u) t ↔
      ∃n,t=1048576*n+593844 ∧ queue (Drain.install.row u) (2*n+1)=[] := by
  rw [locate (returns u) (guard u)]
  apply exists_congr
  intro n
  exact and_congr_right fun e => by
    rw [show t=524288*(2*n+1)+69556 by omega,Drain.pin]

theorem strictlyAfter (u : List Bool) (p : hit (Drain.install.row u) t) :
    ∃j,524288*j<t ∧ ∀k,j≤k → queue (Drain.install.row u) k=[] := by
  obtain ⟨n,e,q⟩ := (pulse u t).mp p
  exact ⟨2*n+1,by omega,Drain.persists q⟩

/-- A listener arriving after the first empty packet obtains both
readings in fewer than three complete slots. -/
theorem listener (u : List Bool) (q : queue (Drain.install.row u) k=[]) (l : 524288*k≤t) :
    ∃v,t≤v ∧ v<t+1048576 ∧ v+524288<t+1572864 ∧ hit (Drain.install.row u) v := by
  let n := (t+454731)/1048576
  exact ⟨1048576*n+593844,by unfold n;omega,by unfold n;omega,by unfold n;omega,
    (pulse u _).mpr ⟨n,rfl,Drain.persists q _ (by unfold n;omega)⟩⟩

theorem detectsEmpty (u : List Bool) :
    (∃t,hit (Drain.install.row u) t) ↔ ∃k,queue (Drain.install.row u) k=[] := by
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨j,_,q⟩ := strictlyAfter u p
    exact ⟨j,q _ (Nat.le_refl _)⟩
  rintro ⟨j,q⟩
  obtain ⟨v,_,_,_,p⟩ := listener u q (Nat.le_refl _)
  exact ⟨v,p⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Sweep
