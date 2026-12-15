import Rule30.TwoSixValvePipeArm

/-!
Compose as many writes as needed. For every permitted choice
of setup delays the unique final port is the same. The list
of letters describes a trace of requests and may include
digits obtained from fresh gate measurements.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray.Field (Board Calibrated)
open Log (address Holds)

abbrev Delay := Port → Nat → Fin 572

inductive Pass (s : Board) (delay : Delay) : Port → List Nat → Port → Prop where
  | nil (u : Port) : Pass s delay u [] u
  | cons {u v z : Port} {d : Nat} {ds : List Nat} :
      Move s u (delay u d).val d v → Pass s delay v ds z → Pass s delay u (d::ds) z

variable {s : Board} {u v z : Port} {o a b : Nat} {w ds : List Nat} {delay : Delay}

theorem Pass.unique (x : Pass s delay u ds v) (y : Pass s delay u ds z) : v=z := by
  induction x with
  | nil => cases y;rfl
  | cons h _ ih =>
    cases y with
    | cons g k =>
      rw [←h.unique g] at k
      exact ih k

theorem transfer (h : Calibrated s) (g : Holds (s.after a) o w)
    (p : 10≤address o w.length) (l : Log.legal ds)
    (x : Log.send (s.after a) o ds=s.after b) (delay : Delay) :
    Pass s delay (station s (address o w.length) a) ds
      (station s (address o (w++ds).length) b) := by
  induction ds generalizing w a with
  | nil =>
    have t := congrArg Board.width x
    change s.width+2*a=s.width+2*b at t
    rw [List.append_nil,show b=a by omega]
    exact .nil _
  | cons d ds ih =>
    obtain ⟨e,c⟩ := Log.legal_cons.mp l
    have f : Holds (s.after (arrival s o a d)) o (w++[d]) := by
      rw [at_row]
      exact g.write e
    have y := ih f (by simp only [address,List.length_append,List.length_singleton] at p ⊢
                       omega) c (by rw [at_row,←Log.send_cons];exact x)
    rw [List.append_assoc,List.singleton_append] at y
    exact .cons (detected h g p e (Nat.le_of_lt_succ (delay _ _).isLt)) y

variable {m : Nat} (p : Ray.Table m) (c : Ray.State m)

def source := Valve.install (Log.input p c)
def checkpoint (n : Nat) := station (source p c) (Grid.frontier c n) (Grid.date p c n)
def letters (n : Nat) :=
  Grid.block p (Grid.state p c n).layout.command.1++
    (Finite.step p (iterateSource (Finite.step p) (Finite.initial c) n)).2

theorem enough (n : Nat) : 10≤Grid.frontier c n := by
  induction n with
  | zero =>
    have x : 3≤Ray.ROM.span m := by unfold Ray.ROM.span;omega
    have y := Nat.mul_le_mul_right (m+1) x
    simp only [Grid.frontier,address,Grid.count,Grid.initialCount,Grid.initialWidth,Ray.ROM.length]
    omega
  | succ n ih =>
    have := Grid.jump c n
    omega

theorem stream (n : Nat) (delay : Delay) :
    Pass (source p c) delay (checkpoint p c n) (letters p c n) (checkpoint p c (n+1)) := by
  have h := Grid.ready p c n
  obtain ⟨w,_,g⟩ := h.fit.active.ready.data.old
  let z := iterateSource (Finite.step p) (Finite.initial c) n
  let o := Ray.ROM.length m
  have a : Log.legal (letters p c n) := Log.legal_both.mpr
    ⟨Grid.legal p _,Log.digits_legal (h.fit.active.ready.data.ok.step p).2⟩
  have y : Log.send (Grid.state p c n).board o (letters p c n)=
      (Grid.state p c (n+1)).board := by
    rw [show Grid.state p c (n+1)=Grid.step (Grid.state p c n) false from Log.next_step ..,
      Grid.board h,(Grid.path h.fit).normal]
    rfl
  have f : Grid.frontier c n=address o (w++Log.raw z).length := by
    rw [Grid.frontier,←(Grid.layout p c n).1,h.fit.count,g.limit]
  have b : Grid.frontier c (n+1)=address o (w++Log.raw z++letters p c n).length := by
    rw [Grid.frontier,←(Grid.layout p c (n+1)).1,(Grid.ready p c (n+1)).fit.count,←y,
      (g.sent a).result.limit]
  have t := enough c n
  rw [f] at t
  rw [Grid.installed] at g
  rw [Grid.installed,Grid.installed] at y
  rw [checkpoint,checkpoint,f,b]
  exact transfer (Valve.calibrated _) g t a y delay

theorem unique (n : Nat) (delay : Delay) (u : Port) :
    Pass (source p c) delay (checkpoint p c n) (letters p c n) u ↔
      u=checkpoint p c (n+1) := by
  exact ⟨fun a => a.unique (stream p c n delay),fun e => e.symm ▸ stream p c n delay⟩

end Rule30.Two.Six.Valve.Pipe
