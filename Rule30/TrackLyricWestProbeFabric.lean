import Rule30.TrackLyricWestProbeLink

/-! One time-homogeneous Boolean circuit for every interior site.
Only the left boundary accepts raw pairs. There is no time or
address argument besides the boundary flag. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def latch (base pulse : Bool) (value old : Color) : Color :=
  if base then if pulse then value else old else 0

def next (base : Bool) (x : Packet) (l c r : History Cell) : Cell :=
  let m := message base x l
  let p := swap base (project Cell.pilot l)
  let y := reply m p c r
  let a := turn base (tag m) (project Cell.first l) (project Cell.first c) (project Cell.first r)
  let b := turn base (y .anchor) (project Cell.second l) (project Cell.second c) (project Cell.second r)
  ⟨m,p,y,a,b,latch base (y .anchor) a.color c.now.a,latch base (y .occupied) b.color c.now.b⟩
def step (base : Bool) (x : Packet) (l c r : History Cell) := shift (next base x l c r) c
def flash (c : History Cell) := c.now.echo .done && decide (c.now.a=c.now.b)

theorem regular (x : Packet) (l c r : History Cell) :
    step false x l c r=step false none l c r := rfl

theorem still (x : Packet) : step false x empty empty empty=empty := rfl

theorem drive (q : Nat → Bool) (t j : Nat) (b : Bool) (e : j=0 → b=q (t+1)) :
    turn (decide (j=0)) b (spool q (j-1) t) (spool q j t) (spool q (j+1) t)=
      rotor q j (t+1) := by
  refine Eq.trans ?_ (spoolStep q t j)
  by_cases h : j=0
  · rw [e h]
  rw [decide_eq_false h]
  rfl

variable (f : Nat → Pair) (D t j : Nat)

theorem forward :
    next (decide (j=0)) (source f D (t+1)) (stack f D t (j-1))
      (stack f D t j) (stack f D t (j+1))=ideal f D j (t+1) := by
  dsimp only [next]
  rw [transfer,pass,bounce,firstMotor,firstMotor,firstMotor,
    secondMotor,secondMotor,secondMotor,
    drive (finish f D) t j _ (by intro e;subst j;rw [lane];rfl),
    drive (port .anchor f D) t j _ (by intro e;subst j;rfl),currentCell]
  by_cases e : j=0
  · subst j
    simp only [ideal,latch,decide_true,if_true,rotor,hold,port]
  simp only [ideal,latch,decide_false,Bool.false_eq_true,if_false,e]

theorem update :
    step (decide (j=0)) (source f D (t+1)) (stack f D t (j-1))
      (stack f D t j) (stack f D t (j+1))=stack f D (t+1) j := by
  rw [step,forward]
  rfl

theorem untouched (h : t<j) : stack f D t j=empty := by
  induction t generalizing j with
  | zero => rw [beginning,if_neg (by omega)]
  | succ t ih =>
    rw [←update,decide_eq_false (by omega),ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    exact still _

theorem reportCell : flash (stack f D t 0)=test f D t := by
  rw [flash,currentCell];rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
