import Rule30.TrackLyricWestProbeReset

/-! Only eleven delayed bits are needed per site. The remaining
state consists of a 23-bit current output and one reset flag. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

abbrev Recent := Packet × Pair × Bool × Bool
abbrev Older := Bool × Bool × Bool
structure Block where
  hot : Bool
  now : Cell
  recent : Recent
  older : Older
abbrev Bank := Nat → Block

def pack (s : Site) : Block :=
  let a := s.body.one
  let b := s.body.two
  ⟨s.hot,s.body.now,(a.msg,a.pilot,a.first.mirror,a.second.mirror),
    (b.pilot.2,b.first.mirror,b.second.mirror)⟩

def old (m : Packet) (p : Pair) (a b : Bool) : Cell :=
  ⟨m,p,fun _ => false,{idle with mirror := a},{idle with mirror := b},0,0⟩
def expand (s : Block) : Site :=
  let a := s.recent
  let b := s.older
  ⟨s.hot,⟨s.now,old a.1 a.2.1 a.2.2.1 a.2.2.2,
    old none (false,b.1) b.2.1 b.2.2⟩⟩

def tick (base : Bool) (x : Packet) (l c r : Block) : Block :=
  pack (sweep base x (expand l) (expand c) (expand r))

theorem outer (x : Packet) (l c r : Block) :
    tick false x l c r=tick false none l c r := rfl

theorem retract (s : Block) : pack (expand s)=s := rfl

theorem exactTick (base : Bool) (x : Packet) (l c r : Site) :
    tick base x (pack l) (pack c) (pack r)=pack (sweep base x l c r) := by
  unfold tick sweep
  dsimp only
  change pack ⟨!base && l.hot,step base x (expand (pack l)).body
    (if !base && l.hot then empty else (expand (pack c)).body)
    (if (!base && l.hot) || c.hot then empty else (expand (pack r)).body)⟩=_
  split <;> split <;> rfl

def reset (b : Bank) : Bank
  | 0 => pack ⟨true,start⟩
  | j+1 => b (j+1)
def pulse (x : Packet) (b : Bank) : Bank :=
  fun j => tick (decide (j=0)) x (b (j-1)) (b j) (b (j+1))
def run (b : Bank) (f : Nat → Pair) (D : Nat) : Nat → Bank
  | 0 => reset b
  | t+1 => pulse (source f D (t+1)) (run b f D t)

variable (b : Bank) (f : Nat → Pair) (D t j : Nat)

theorem agree :
    run b f D t j=pack (cycle (fun i => expand (b i)) f D t j) := by
  induction t generalizing j with
  | zero => cases j <;> rfl
  | succ t ih =>
    rw [run,pulse,ih,ih,ih,exactTick];rfl

theorem portCell : (run b f D t 0).now=ideal f D 0 t := by
  rw [agree,pack,boundary]
  exact currentCell ..

def lit (c : Cell) := c.echo .done && decide (c.a=c.b)

theorem light : lit (run b f D t 0).now=test f D t := by
  rw [portCell];rfl

theorem again (v : Bank) (h : j≤t) :
    run b f D t j=run v f D t j := by
  rw [agree,agree,restart _ _ _ (fun i => expand (v i)) h]

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
