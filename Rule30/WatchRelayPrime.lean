import Rule30.WatchRelayRead

/-!
Initialize a train by a literal AND. At tick 27 the AND is a
physical cell. A speed choice encodes it in a block count.
The common receiver makes it the first moving register.
-/
namespace Rule30.Watched.Control.Fifteen.Relay.Prime

open Store FeedRail
open Twelve.Guard (distance returned deadline rail)

def trace (k : Nat) := bits (4*(k+4))++plan receive
def source (k x : Nat) (p : Rail) := build (FeedRail.rewind (trace k) p) (pack (k+4) x)
def word (k x : Nat) := output (arrival (k+4) x)
def start (k x : Nat) (ss : List Stage) (p : Rail) :=
  shift (length ss) (source k x (compile ss p))
def elapsed (k : Nat) (ss : List Stage) := Gate.ready k+cost ss
def load (k x : Nat) (ss : List Stage) (cs : List Nat) :=
  shift (distance (elapsed k ss)) (start k x ss (rail (elapsed k ss) cs))
def result (k x : Nat) (ss : List Stage) := returned (elapsed k ss) (finalWord ss (word k x))
def full (k x : Nat) (ss : List Stage) (ops : List Instruction) := load k x ss (train ops probe)

variable {x k : Nat} {a b : Bool}

theorem length_trace (k : Nat) : (trace k).length=Gate.ready k := by
  rw [trace,List.length_append,size,receive_time,Gate.ready];omega

theorem output_ok (h : Gate.Data x a b) (l : 3≤k) :
    Receiver (arrival (k+4) x) (a && b) := by
  have t := (h.depart false l).2.read l
  rw [Bool.xor_false] at t
  rw [arrival,show 4*(k+4)=3+Gate.rounds k by unfold Gate.rounds;omega,
    (together _ _ _).2,(h.begin k).2.1,combine k 3]
  exact t

theorem launch (h : Gate.Data x a b) (l : 3≤k) (p : Rail) :
    Held (word k x) (a && b) ∧
    Gap (source k x p) (Gate.ready k) (build p (word k x <<< 1)) := by
  obtain ⟨a,b,c⟩ := Stage.receive_ok (output_ok h l)
  have f := journey (bits:=bits (4*(k+4))) (pass x (k+4)).1 (FeedRail.rewind (plan receive) p)
  have g := journey a p
  rw [size,show 9*(4*(k+4))=36*(k+4) by omega] at f
  rw [receive_time,←low b] at g
  rw [source,trace,chain]
  exact ⟨c,f.trans g⟩

theorem next (h : Gate.Data x a b) (l : 3≤k) (ss : List Stage) (p : Rail) :
    Held (word k x) (a && b) ∧
    run (start k x ss p) (Gate.ready k)=Relay.start ss p (word k x) := by
  obtain ⟨u,g⟩ := launch h l (compile ss p)
  rw [start,moved,g.eq]
  exact ⟨u,rfl⟩

theorem finish (h : Gate.Data x a b) (l : 3≤k) (ss : List Stage) (p : Rail) :
    Held (finalWord ss (word k x)) (evaluate ss (a && b)) ∧
    run (start k x ss p) (elapsed k ss)=build p (finalWord ss (word k x) <<< 1) := by
  obtain ⟨u,g⟩ := next h l ss p
  rw [elapsed,run_add,g]
  exact completes u ss p

theorem deliver (h : Gate.Data x a b) (l : 3≤k) (ss : List Stage) (cs : List Nat) :
    Held (result k x ss) (evaluate ss (a && b)) ∧
    Gap (load k x ss cs) (deadline (elapsed k ss)) (input cs (result k x ss)) :=
  Twelve.Guard.shield (finish h l ss (rail (elapsed k ss) cs)).1 cs
    (start k x ss) (fun p => (finish h l ss p).2)

theorem schedule (h : Gate.Data x a b) (l : 3≤k) (ss : List Stage) (ops : List Instruction) :
    match verdict ops (evaluate ss (a && b)) with
    | none => ¬alarm.eventually (full k x ss ops)
    | some i => First (full k x ss ops) (deadline (elapsed k ss)+(100*i+1)) := by
  obtain ⟨u,g⟩ := deliver h l ss (train ops probe)
  have p := exact_time ops u
  cases e : verdict ops (evaluate ss (a && b)) <;> rw [e] at p
  · exact mt g.eventual.mp p
  rename_i i
  exact g.completes (n:=100*i+1) p

theorem input_cells (h : Gate.Data x a b) (k : Nat) (p : Rail) :
    let z := source k x p
    z (site (k+4) 1)=a ∧ z (site (k+4) 2)=b ∧
    run z 27 (site (k+3) 7)=(a && b) := by
  have t (r : Rail) (y d i : Nat) : build r (pack d y) (site d i)=y.testBit i := by
    rw [site,Control.right,←Nat.testBit_shiftRight,extract]
  have g := journey (bits:=bits 3) (h.begin k).1
    (FeedRail.rewind (bits (Gate.rounds k)++plan receive) p)
  rw [size,show feed (bits 3) (pack (k+4) x)=pack (k+3) (Gate.token x) from (h.begin k).2.1] at g
  dsimp only
  rw [source,trace,show 4*(k+4)=3+Gate.rounds k by unfold Gate.rounds;omega,time,
    List.append_assoc,chain,g.eq,t,t,t]
  exact ⟨h.bits.1,h.bits.2,(h.begin k).2.2⟩


theorem registers (h : Gate.Data x a b) (l : 3≤k) (xs ys : List Stage) (s : Stage) (cs : List Nat) :
    let ss := xs++s::ys
    let z := load k x ss cs
    let t := Gate.ready k+cost xs
    let n : Int := ↑(distance (elapsed k ss))
    let j : Int := n+↑(length ss)
    let d : Int := n+↑(length ys)
    let i := d+↑s.width
    let u := run z t
    let v := run z (t+s.cut)
    let y := run z (t+s.duration)
    z (j+site (k+4) 1)=a ∧ z (j+site (k+4) 2)=b ∧
    run z 27 (j+site (k+3) 7)=(a && b) ∧
    u i=(!s.bit) ∧ u (i+1)=false ∧ u (i+2)=evaluate xs (a && b) ∧
    v (d+3)=(u (i+2) && !u i) ∧ v (d+5)=(!v (d+3)) ∧ y (d+2)=v (d+5) ∧
    run z (deadline (elapsed k ss)) 2=evaluate ss (a && b) := by
  let ss := xs++s::ys
  let p := rail (elapsed k ss) cs
  obtain ⟨f,g,m⟩ := input_cells h k (compile ss p)
  obtain ⟨u,e⟩ := next h l ss p
  have t := ports u xs ys s p
  obtain ⟨w,z⟩ := deliver h l ss cs
  dsimp only
  rw [z.eq,stored _ w]
  have cut := show ∀ n : Nat, ∀ r : Int, ↑n+r-↑n=r by intros;omega
  simp only [and_true,load,moved,shift,Int.add_assoc,cut]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [start,shift,cut];exact f
  · simp only [start,shift,cut];exact g
  · simp only [start,moved,shift,cut];exact m
  rw [Nat.add_assoc,Nat.add_assoc,run_add (t:=Gate.ready k),run_add (t:=Gate.ready k),
    run_add (t:=Gate.ready k),e]
  simpa only [ss,and_true,Int.add_assoc] using t

end Rule30.Watched.Control.Fifteen.Relay.Prime
