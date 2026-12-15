import Rule30.TwoReachRaceRelayArithmetic

/-!
Choose the final countdown and a delay to return to the same absolute
site. One finite controller can use this chain indefinitely. The same
site remains usable after a deliberate single-tick change to a decision.
-/
namespace Rule30.Two.Reach.Race.Timed.Relay.Chain
open Feedback.Five
open Routing.Op (LeftEq)

def tune (r : Router) (a : Rearm.Command) (b : Setup) (n v : Nat) : Chain :=
  let k := Feedback.Five.Joint.width v
  let m := (8*(a.k+b.width+k)+120*slots n+6*r.turns-(67+12928*a.count)+12927)/12928
  ⟨r,a,b,n,⟨m,k,v,Feedback.Five.Joint.width_ok v⟩⟩

def Fits (d : Chain) := d.span 0≤d.time
def pad (d : Chain) := d.time-d.span 0
def period (d : Chain) := d.time+d.pad
def tail (d : Chain) := d.a.tile :: tile d.b d.n :: d.c.tile :: Guarded.delay d.pad
def block (d : Chain) := Guarded.block d.r.tile d.tail
def seed (d : Chain) := Guarded.constant d.block
def Ready (d : Chain) := Guarded.Ready d.block
def resume (d : Chain) (x : Row) (e : Bool) := Guarded.after (d.out x e) d.pad (2*d.pad)

theorem fits (r : Router) (a : Rearm.Command) (b : Setup) (n v : Nat) :
    (tune r a b n v).Fits := by
  unfold Fits span time
  dsimp only [tune]
  unfold Router.cells Router.ticks Rearm.Command.cells Rearm.Command.ticks
    Rearm.duration Rearm.opening cells ticks Setup.handoff
  dsimp only
  omega

variable {d : Chain} {x : Row}

theorem duration (p : d.Fits) :
    d.period=18704+7*d.r.turns+142208*(d.a.count+d.c.count)+700*slots d.n := by
  unfold period pad
  unfold Fits at p
  unfold time span Router.cells Router.ticks Rearm.Command.cells Rearm.Command.ticks
    Rearm.duration Rearm.opening cells ticks Setup.handoff at *
  omega

theorem counts (p : d.Fits) : d.block.ticks=d.period ∧ d.block.cells=d.period := by
  change Guarded.ticks (d.r.tile :: d.tail)=_ ∧ Guarded.cells (d.r.tile :: d.tail)=_
  simp only [tail,Guarded.ticks,Guarded.cells,Guarded.delay.ticks,Guarded.delay.cells]
  change d.r.ticks+(d.a.ticks+(ticks d.b d.n+(d.c.ticks+d.pad)))=d.period ∧
    d.r.cells+(d.a.cells+(cells d.b d.n+(d.c.cells+2*d.pad)))=d.period
  unfold Fits at p
  unfold period pad
  unfold time span at *
  omega

theorem periodic (p : d.Fits) :
    ∃ a r : Nat, 0<r ∧ a+r≤2^(2*d.period) ∧
      ∀ q i, i< -(d.period:Int)-a → d.seed q (i-r)=d.seed q i := by
  have t := Guarded.bounded d.block
  rw [Guarded.span,(counts p).2,(counts p).1,Nat.max_eq_right (by omega)] at t
  exact t

theorem one_input (d : Chain) (i : Int) : d.seed false i≠d.seed true i ↔ i=0 :=
  Guarded.single _ _

theorem return_actual (p : d.Fits) (x : Row) (e : Bool) :
    d.resume x e=run (Motion.test d.r x e) (d.period-13*d.r.turns) := by
  have eq : d.out x e=(fun i => run (Motion.test d.r x e) (d.time-13*d.r.turns)
      (i-((d.span 0:Int)-d.time))) := by funext i;rw [out_actual];congr 1;omega
  funext j
  rw [resume,eq,Guarded.after,Rotor.Front.shift,Ruler.frame,Recurrent.translate,←run_add]
  unfold Fits at p
  rw [show d.time-13*d.r.turns+d.pad=d.period-13*d.r.turns by
    unfold period time Router.ticks;omega]
  congr 1
  unfold pad
  omega

theorem natural (p : d.Fits) (x : Row) : d.resume x false=run x d.period := by
  rw [resume,out_natural,Guarded.after_after]
  unfold Fits at p
  rw [show d.span 0+2*d.pad=d.period by unfold period pad;omega]
  funext i
  rw [Guarded.after,Rotor.Front.shift,Ruler.frame]
  change run x d.period _=_
  congr 1
  unfold period
  omega

theorem round (h : d.Ready x) (e : Bool) :
    d.Trace x e ∧ d.Ready (d.resume x e) ∧ d.resume x e 0=d.out x e 0 := by
  let p : Guarded.Stream := fun _ => d.block
  let y := Guarded.tape p 0
  let z := Guarded.compile (Guarded.delay d.pad) y
  have u := Guarded.supply p 0
  rw [Guarded.repeated (p:=p) (i:=0) (k:=1) (fun _ _ => rfl)] at u
  have a : LeftEq x (d.target z) := h.1.trans u
  have seen := (execute (d:=d) (w:=0) (x:=x) (fun _ _ => rfl) a e).1
  have f : LeftEq x (d.r.tape (Rearm.tile d.a (make d.b d.n (Rearm.tile d.c z)))) := a
  obtain ⟨_,r,_,g⟩ := Router.send f e
  obtain ⟨_,s,_,j⟩ := d.a.tile.send r g
  obtain ⟨_,m,_,k⟩ := (tile d.b d.n).send s j
  obtain ⟨_,l,_,b⟩ := d.c.tile.send m k
  have low : LeftEq (d.out x e) (Guarded.compile (Guarded.delay d.pad) y) := l
  obtain ⟨_,v,c,t⟩ := Guarded.go _ low b
  rw [Guarded.delay.ticks,Guarded.delay.cells] at v c t
  rw [Guarded.delay.compute] at c
  exact ⟨seen,⟨v,t⟩,c⟩

theorem forever (p : d.Fits) (q : Bool) (i : Nat) :
    let x := run (d.seed q) (d.period*i)
    d.Trace x false ∧ run (d.seed q) (d.period*(i+1)) 0=d.out x false 0 := by
  have u := counts p
  have h : d.Ready (run (d.seed q) (d.period*i)) := (Guarded.start d.block q).live u.1 u.2 i
  have r := round h false
  rw [natural p] at r
  dsimp only
  rw [Nat.mul_succ,run_add]
  exact ⟨r.1,r.2.2⟩

end Rule30.Two.Reach.Race.Timed.Relay.Chain
