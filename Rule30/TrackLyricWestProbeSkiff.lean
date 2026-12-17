import Rule30.TrackLyricWestProbeErase

/-! Two extra bits per site implement the erasing return. The
original fast occupancy channel doubles as an eraser. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1500

structure Stage where
  core : Block
  live : Bool
  past : Bool
abbrev Chain := Nat → Stage
def width : Bits Stage 37 :=
  (alphabet.link duo).via (fun s => (s.core,s.live,s.past))
    (fun y => ⟨y.1,y.2.1,y.2.2⟩) (fun _ => rfl)

def emit (c : Cell) := sense .occupied c.msg none false
def linkAt (base : Bool) (x : Packet) (l c r : Stage) : Stage :=
  let s := tick base x l.core c.core r.core
  let prev := !s.hot && c.live
  let back := !(s.hot || c.core.hot) && r.past
  ⟨s,emit s.now || (!s.now.echo .occupied && back),prev⟩
def startAt (b : Chain) : Chain
  | 0 => ⟨pack ⟨true,start⟩,false,false⟩
  | j+1 => b (j+1)
def move (x : Packet) (b : Chain) : Chain :=
  fun j => linkAt (decide (j=0)) x (b (j-1)) (b j) (b (j+1))
def flow (b : Chain) (f : Nat → Pair) (D : Nat) : Nat → Chain
  | 0 => startAt b
  | t+1 => move (source f D (t+1)) (flow b f D t)
def projectBank (b : Chain) : Bank := fun j => (b j).core
def prior (f : Nat → Pair) (D j t : Nat) :=
  decide (0<t) && slow f D j (t-1)

variable (b : Chain) (f : Nat → Pair) (D : Nat) {j t : Nat}

theorem quiet (h : t≤j) : slow f D j t=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨k,g,u,a,_⟩ := (path ..).mp e
  have := g.1
  omega

theorem emission (j t : Nat) : emit (ideal f D j t)=born f D j t := by
  unfold emit born localBit
  change sense .occupied (lane f D j t) _ _=_
  cases e : lane f D j t <;> rfl

theorem core (j t : Nat) :
    (flow b f D t j).core=run (projectBank b) f D t j := by
  induction t generalizing j with
  | zero => cases j <;> rfl
  | succ t ih =>
    rw [flow,move,linkAt]
    dsimp only
    rw [ih,ih,ih]
    rfl

theorem coreAt (l : j≤t) :
    (flow b f D t j).core.hot=decide (t=j) ∧
    (flow b f D t j).core.now=ideal f D j t := by
  rw [core,agree,clean _ _ _ l]
  exact ⟨rfl,currentCell ..⟩

theorem recurs (j t : Nat) :
    slow f D j (t+1)=
      (born f D j (t+1) || (!fast f D j (t+1) && prior f D (j+1) t)) := by
  cases t with
  | zero => simp [slow,prior]
  | succ t => simp [slow,prior]

theorem safe (l : j≤t) :
    (flow b f D t j).live=slow f D j t ∧ (flow b f D t j).past=prior f D j t := by
  induction t generalizing j with
  | zero =>
    obtain rfl : j=0 := by omega
    rw [quiet _ _ (by omega)]
    exact ⟨rfl,rfl⟩
  | succ t ih =>
    have left : (!(flow b f D (t+1) j).core.hot && (flow b f D t j).live)=prior f D j (t+1) := by
      rw [(coreAt b f D l).1,prior,decide_eq_true (Nat.succ_pos t),Bool.true_and,Nat.add_sub_cancel]
      by_cases e : t+1=j
      · rw [decide_eq_true e,quiet _ _ (by omega)];rfl
      rw [decide_eq_false e,(ih (j:=j) (by omega)).1];rfl
    have right : (!((flow b f D (t+1) j).core.hot || (flow b f D t j).core.hot) &&
        (flow b f D t (j+1)).past)=prior f D (j+1) t := by
      rw [(coreAt b f D l).1]
      by_cases e : t+1=j
      · rw [decide_eq_true e,prior,quiet _ _ (by omega),Bool.and_false];rfl
      rw [decide_eq_false e,(coreAt b f D (j:=j) (t:=t) (by omega)).1]
      by_cases a : t=j
      · rw [decide_eq_true a,prior,quiet _ _ (by omega),Bool.and_false];rfl
      rw [decide_eq_false a,(ih (j:=j+1) (by omega)).2];rfl
    refine ⟨?_,left⟩
    change (emit (flow b f D (t+1) j).core.now ||
      (!(flow b f D (t+1) j).core.now.echo .occupied &&
        (!((flow b f D (t+1) j).core.hot || (flow b f D t j).core.hot) &&
          (flow b f D t (j+1)).past)))=_
    rw [right,(coreAt b f D l).2,emission,recurs]
    rfl

theorem listen (t : Nat) :
    (flow b f D t 0).live=slow f D 0 t ∧ (flow b f D t 0).core.now=ideal f D 0 t :=
  ⟨(safe b f D (Nat.zero_le _)).1,(coreAt b f D (Nat.zero_le _)).2⟩

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
