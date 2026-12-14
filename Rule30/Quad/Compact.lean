import Rule30.Quad.Seed

/-!
A short stationary instance. A packet is read at tick 45, and a
return carrier emerges seventeen ticks later. Its value is the
complement of the sample. One complete cycle costs 272 ticks.
-/
namespace Rule30.Quad.Compact
open Packet Plan.Packed
open Station
open Preload (Bits Before rewind)
open ReturnMemory (Out outgoing)
open Center.Reverse (word short)
open Center (word_bit)
open FiniteDriver (Machine)

def body := 0x3204
def wordOf (b : Bool) := join 1 14 body (state (Adapter.sample b))
def steps (b : Bool) :=
  if b then [true,false,false,true,true,true,true] else [false,false,true,true,true,true,true]

def destination (b : Bool) : Nat := if b then 0x121d else 0x11a9

private theorem checks : ∀ b : Bool,
    let z := shrink 36 (wordOf b) (steps b)
    13 ≤ z.1 ∧ agree 13 z.2 (destination b)=true ∧
    (outgoing (!b)).testBit (destination b)=true ∧ destination b < 2^13 ∧
    elapsed (steps b)=17 := by decide +kernel

set_option maxHeartbeats 1500000 in
private theorem common (b : Bool) (t : Nat) (v : Bits) (le : t≤17) :
    rewind (wordOf false) t v = rewind (wordOf b) t v := by
  have ok : ∀ a : Bool, ∀ i : Fin 17,
      let x := evolve (wordOf false) i.val
      let y := evolve (wordOf a) i.val
      x.testBit 0=y.testBit 0 ∧
      (x.testBit 0 || x.testBit 1)=(y.testBit 0 || y.testBit 1) := by decide +kernel
  induction t generalizing v with
  | zero => rfl
  | succ i ih =>
    have h := ok b ⟨i,by omega⟩
    simp only [rewind]
    rw [ih _ (by omega),pre_eq v h.1 h.2]

def driver :=
  (Machine.delay (fun i => body.testBit (13-i)) 14).comp
    (BranchLoop.rewindDriver (wordOf false) 17)

def processor : Processor where
  driver := driver
  send := Bool.not
  ticks := 17
  length := 21
  execute := by
    intro x v b h
    have e : driver.run v = Adapter.write body 14 (rewind (wordOf b) 17 v) := by
      funext i
      rw [driver,Machine.combine,BranchLoop.rewind_run,common b 17 _ (by decide),
        Machine.delay_ok,Adapter.write]
    rw [e] at h
    obtain ⟨m,p⟩ := Adapter.written (a:=body) (n:=14) h.strip
    have whole : Has x (-37) 36 (wordOf b) :=
      m.append (m:=22) (b:=state (Adapter.sample b))
        (by rw [show (-23:Int)-↑(14:Nat)+↑(14:Nat)= -23 by omega];exact h.state)
    constructor
    · intro i
      rw [show -↑(21:Nat)-↑i=(-37:Int)+↑(17:Nat)-1-↑i by omega]
      have l : Before x (-37) (i+1) (rewind (wordOf b) 17 v) := p _
      exact Adapter.beat l (fun _ hi => whole _ (by omega)) i (by omega)
    have ok := checks b
    dsimp only at ok
    have endWord := (shrink_sound whole (steps b) (by omega)).replace ok.1 ok.2.1
    rw [ok.2.2.2.2] at endWord
    have eq : word (run x 17) (-↑(21:Nat)+1) 13 = destination b := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases lt : i<13
      · rw [word_bit _ _ lt]
        exact (endWord i lt).symm
      have le := Nat.pow_le_pow_right (show 0<2 by decide) (show 13≤i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ok.2.2.2.1 le)]
    rw [Out,Center.Cycle.Member,eq]
    exact ok.2.2.1

theorem period : Station.duration processor=272 := rfl

theorem every (b : Bool) (u k : Nat) :
    let x := seed processor b u
    let y := run x (k*272)
    run x (k*272+35) 1 = Probe.event y 0 ∧
    Out (run x (k*272+272)) 0 (!(Probe.event y 0)) := by
  have h := (prepared processor b u).forever k
  dsimp only
  rw [run_add,run_add]
  exact ⟨h.read,h.next.data⟩

end Rule30.Quad.Compact
