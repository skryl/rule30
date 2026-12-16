import Rule30.CanalBallotRepairSeries

/-! One literal p at d+52, one fixed high at d+54 and otherwise the
natural background through d+469. The initial cyclic-tag word is p11. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
open Meter.Thirteen
open Cycle (slot solo pair)
open Compass.Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 3500

def Seed (x : Row) (d : Int) (p : Bool) := ∀j≤d+469,x j=Gate.board d p true j
def first (g : Fin 10 → Bool) : Nat → Word
  | 0 => [g 2,g 3,g 4]
  | 1 => [g 0,g 2] ++ slot (!g 1) (g 4)
  | 2 => [g 0] ++ slot (g 2) (g 1) ++ [g 8]
  | 3 => slot (g 2) (g 0) ++ [g 4,g 6,g 7]
  | 4 => [g 0,g 3,g 2]
  | 5 => [g 1,!g 3] ++ slot (!g 6) (g 4)
  | 6 => slot (g 0) (g 2) ++ [g 4,g 3]
  | 7 => [g 2,g 0]
  | _ => []

def eight (x : Row) (d : Int) := slot (!x (d+50)) (x (d+49)) ++ [x (d+47)]

variable {x : Row} {d : Int} {p : Bool} {k n : Nat}

theorem board (d : Int) (p : Bool) : Seed (Gate.board d p true) d p := fun _ _ => rfl

theorem Seed.input (h : Seed x d p) : Gate.Input x d p true :=
  fun i g => h i (by omega)

set_option maxHeartbeats 1500000 in
private theorem batch : ∀ p : Bool,∀ i : Fin 8,
    let z := Gate.advance i.val 11 (Gate.word p true)
    Gate.toward i.val 11 (Gate.word p true) z=true ∧
    first (fun j => z.testBit (49+j.val)) i.val=(Cycle.current (p,true) i.val).tape := by
  decide +kernel

theorem Seed.boot (h : Seed x d p) (a : k<8) :
    first (Gate.Tag.window (run x k) d) k=(Cycle.current (p,true) k).tape := by
  obtain ⟨e,q⟩ := batch p ⟨k,a⟩
  have r := (h.input.start.play e (by dsimp;omega)).2
  have w : Gate.Tag.window (run x k) d=
      fun i : Fin 10 => (Gate.advance k 11 (Gate.word p true)).testBit (49+i.val) := by
    funext i
    exact r.read (by dsimp;omega)
  rw [w]
  exact q

theorem Seed.inlet (h : Seed x d false) : Ready (run x 641) (d-164) := by
  have r := (train (Train.regular h 1)).2
  rwa [←run_add,show d-82-41*↑(1:Nat)-41=d-164 by omega] at r

theorem Seed.prior (h : Seed x d false) (n i : Nat) (a : i<641) :
    ¬hit (run x i) (d-164-41*↑n) := by
  have r := (h.input.arrive (u:=false) (v:=false) (by decide) (4+n)).1.2 i (by omega)
  dsimp only at r
  rwa [Gate.genuine,show d-41*↑(4+n:Nat)=d-164-41*↑n by omega] at r

theorem Seed.quiet (h : Seed x d true) (k i : Nat) :
    ¬hit (run x i) (d-41*↑k) := by
  have r := h.input.block (u:=false) (v:=false) (by decide) (by decide) k i
  rwa [Gate.genuine] at r

theorem Seed.natural (h : Seed x d true) (t : Nat) : Lower (run x t) d (11+t) := by
  induction t with
  | zero =>
    intro j
    rw [run,h _ (by omega),Gate.board,if_neg (by omega),if_neg (by omega),Poll.seaLower]
  | succ t ih => exact ih.next (by simpa using h.quiet 0 t)

theorem Seed.eighth (h : Seed x d p) :
    eight (run x 579) (d-164)=(Cycle.current (p,true) 8).tape := by
  cases p
  · have r := (Train.regenerate h 0).1
    rw [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at r
    rw [eight,(Train.earlyRead r).1,show d-164+47=d-164+1+↑(46:Nat) by omega,
      Train.low r (by decide)]
    rfl
  rw [eight,show d-164+50=d-↑(114:Nat) by omega,show d-164+49=d-↑(115:Nat) by omega,
    show d-164+47=d-↑(117:Nat) by omega,h.natural,h.natural,h.natural]
  rfl

theorem Seed.endless (h : Seed x d false) (n : Nat) :
    Show (run x) (d-164-82*↑n) (641+258*n) false false := by
  have q := h.inlet.forever n
  unfold Show at q ⊢
  rw [Nat.add_assoc,Nat.add_assoc,run_add x 641,run_add x 641,run_add x 641]
  exact q

theorem Seed.stop (h : Seed x d true) : Show (run x) (d-164) 641 true false := by
  unfold Show
  rw [zero,one,two,show d-164+26=d-↑(138:Nat) by omega,
    show d-164+25=d-↑(139:Nat) by omega,show d-164+24=d-↑(140:Nat) by omega,
    show d-164+19=d-↑(145:Nat) by omega,show d-164+1=d-↑(163:Nat) by omega,
    h.natural,h.natural,h.natural,h.natural,h.natural]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
