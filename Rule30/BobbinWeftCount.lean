import Rule30.BobbinWeftPort
import Rule30.ForwardLoomBobbinCounter

/-! Load a whole generated counter array on the rejecting branch.
Both operands in the recurring increment reach real phase-two
commands on the stationary-detector orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Fifo.Gear
open Fifo.Gear.Ring (Pair Bank stage)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxRecDepth 12000

def readings (s : List (Word → Word → Pair)) (x y : Word) := s.map (fun g => g x y)

theorem meterWidth (w : Bank) : (Counter.seed w).length=Fifo.Gear.Counter.start w := by
  rw [Counter.seed,List.length_append,Counter.bodySize,trailerSize]
  rfl

def meter (f : Word → Bool) (s : List (Word → Word → Pair)) : Port where
  accept := f
  code x y := Counter.seed (readings s x y)
  size := 15320*s.length+7659
  width x y := by rw [meterWidth,Fifo.Gear.Counter.start,readings,List.length_map]
  safe _ _ _ := Counter.live _

theorem enough (w : Bank) (n : Nat) :
    (Counter.seed w).length+n≤Counter.time w n := by
  rw [meterWidth]
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have g : ∀i,0<Ring.cost i := by decide
    have := g (stage n)
    rw [Counter.time]
    omega

theorem sync {u v : Bank} (h : u.length=v.length) (n : Nat) : Counter.time u n=Counter.time v n := by
  induction n with
  | zero => rw [Counter.time,Counter.time,Fifo.Gear.Counter.start,Fifo.Gear.Counter.start,h]
  | succ n ih => rw [Counter.time,Counter.time,ih,Counter.work,Counter.work,h]

variable (c : Port) (x y : Word)

def sweepAt (w : Bank) (n : Nat) := c.offset x y+Counter.time w n
def lowAt (w l : Bank) (n : Nat) := sweepAt c x y w n+(Counter.work l+Counter.low (stage n))
def highAt (w l : Bank) (n : Nat) := sweepAt c x y w n+(Counter.work l+Counter.high (stage n))

theorem running (e : c.accept x=false) {w : Bank} (h : c.code x y=Counter.seed w) (n : Nat) :
    let t := sweepAt c x y w n
    n≤t ∧ n≤time c.task x y t ∧
    Fifo.phase t=phi (stage n) ∧
    line source (seed c.task x y) t=Counter.page (stage n) w ∧
    seen c.task x y t (Counter.page (stage n) w) := by
  have g := enough w n
  have q := c.tracks x y e (Counter.time w n) (by rw [h];omega)
  have a := Counter.runs w n
  rw [h,a.atWord,a.atPhase] at q
  have l : n≤sweepAt c x y w n := by unfold sweepAt;omega
  exact ⟨l,Nat.le_trans l (elapsed c.task x y e _),q.1,q.2,
    read _ _ _ (forever c.task x y e _) q.2⟩

variable {l r : Bank} {d : Pair}

theorem cycleOrder (n : Nat) :
    let w := l++d::r
    sweepAt c x y w n<lowAt c x y w l n ∧
    lowAt c x y w l n<highAt c x y w l n ∧
    highAt c x y w l n<sweepAt c x y w (n+1) := by
  have g := Counter.dates (stage n)
  dsimp only [highAt,lowAt,sweepAt,Counter.work]
  rw [Counter.time,Counter.work,List.length_append,List.length_cons]
  omega

theorem operands (e : c.accept x=false) (h : c.code x y=Counter.seed (l++d::r)) (n : Nat) :
    let w := l++d::r
    let z := Counter.value d n
    Writes c.task x y (lowAt c x y w l n) z.2 ∧
    Writes c.task x y (highAt c x y w l n) z.1 := by
  let w := l++d::r
  have g : (c.code x y).length≤Counter.time w n := by
    rw [h]
    exact Nat.le_trans (Nat.le_add_right _ _) (enough w n)
  have a := Counter.repeated l r d n
  dsimp only [lowAt,highAt,sweepAt]
  rw [Nat.add_assoc,Nat.add_assoc]
  constructor
  · refine c.writes x y e (Nat.le_trans g (Nat.le_add_right _ _)) a.2.1 ?_
    rw [h]
    exact a.1.1
  refine c.writes x y e (Nat.le_trans g (Nat.le_add_right _ _)) a.2.2.1 ?_
  rw [h]
  exact a.1.2

theorem increment (e : c.accept x=false) (h : c.code x y=Counter.seed (l++d::r)) (n : Nat) :
    let w := l++d::r
    let z := Counter.value d n
    let u := lowAt c x y w l
    let v := highAt c x y w l
    n<time c.task x y (u n) ∧
    time c.task x y (u n)<time c.task x y (v n) ∧
    time c.task x y (v n)<time c.task x y (u (n+1)) ∧
    Writes c.task x y (u n) z.2 ∧ Writes c.task x y (v n) z.1 ∧
    Writes c.task x y (u (n+1)) (!z.2) ∧ Writes c.task x y (v (n+1)) (z.1 ^^ z.2) := by
  have g := (running c x y e h n).2.1
  have a := cycleOrder c x y (l:=l) (d:=d) (r:=r) n
  have b := cycleOrder c x y (l:=l) (d:=d) (r:=r) (n+1)
  have m := forever c.task x y e
  have v := operands c x y e h n
  exact ⟨Nat.lt_of_le_of_lt g (earlier _ _ _ (m _) a.1),earlier _ _ _ (m _) a.2.1,
    earlier _ _ _ (m _) (Nat.lt_trans a.2.2 b.1),v.1,v.2,operands c x y e h (n+1)⟩

end Rule30.ForwardLoom.Bobbin.Weft
