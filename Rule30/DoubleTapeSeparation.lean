import Rule30.DoubleTapeReach
import Rule30.DoubleTapeReachTable

/-! The intervention changes the next carry position. The resulting
hold versus toggle at ray 177 holds at every starting time, including
the synchronized zero probes where its initial value agrees. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler
open Transit.Front (Rays)

variable {x : Row}

private theorem step31 {u : Nat} (h : Strip x 31 u) (k : Nat) :
    Strip (frame x (101*k)) 31 (reachTrail u k) := by
  induction k generalizing x u with
  | zero => rw [Nat.mul_zero,Ruler.origin,reachTrail];exact h
  | succ k ih =>
    rw [show 101*(k+1)=101+101*k by omega,add,reachTrail]
    exact ih h.chunk

private theorem verify31 {u z : Nat} (h : Strip x 31 u) {l : List Nat}
    (e : verifyTrail u z l=true) : Strip (cycle x (l.length+1)) 31 z := by
  induction l generalizing x u with
  | nil =>
    rw [verifyTrail,beq_iff_eq] at e
    rw [←e]
    exact step31 h 160
  | cons a l ih =>
    rw [verifyTrail,Bool.and_eq_true,beq_iff_eq] at e
    have t : Strip (cycle x 1) 31 a := e.1 ▸ step31 h 160
    rw [List.length_cons,show l.length+1+1=1+(l.length+1) by omega,cycle.plus]
    exact ih t e.2

set_option maxHeartbeats 4000000 in
private theorem initial31 (v : Bool) : Strip (twin v) 31 (startWord v) := by
  have test (b : Bool) (i : Fin 31) :
      twin b (170+i.val)=(startWord b).testBit i.val := by
    cases b <;> decide +revert +kernel
  exact ⟨by cases v <;> decide,fun i hi => test v ⟨i,hi⟩,(twin.ready v).1.1.2.2⟩

private theorem first31 (v : Bool) (e : verifyTrail (startWord v) (endWord v) (reachWords v)=true) :
    frame (twin v) 16184 177=true := by
  let f := if v then 222523132 else 222498718
  have first : reachTrail (startWord v) 160=f := by
    cases v <;> rw [reachWords,verifyTrail,Bool.and_eq_true,beq_iff_eq] at e <;> exact e.1
  have t := (step31 (initial31 v) 160).slice 24 7 (by decide) (by decide)
  rw [first,←add] at t
  exact t.trans (by unfold f;cases v <;> decide +kernel)

private theorem final31 (v : Bool) (e : verifyTrail (startWord v) (endWord v) (reachWords v)=true) :
    Strip (cycle (twin v) 64) 31 (endWord v) := by
  have t := verify31 (initial31 v) e
  rw [show (reachWords v).length=63 by cases v <;> decide] at t
  exact t

theorem twin.seventh (v : Bool) {a : Nat → Int} (h : Rays (twin v) 16160 a) :
    a 6=if v then 177 else 170 := by
  have A := initial31 v
  have B := final31 v (reachTable v)
  have test (b : Bool) (i : Fin 31) :
      ((endWord b).testBit i.val=(startWord b).testBit i.val) ∨
        i.val<(if b then 8 else 1) := by
    cases b <;> decide +revert +kernel
  apply (h 6).unique
  constructor
  · cases v
    · exact fun eq => (show (endWord false).testBit 0≠(startWord false).testBit 0 by decide)
        (((B.2.1 0 (by decide)).symm.trans eq).trans (A.2.1 0 (by decide)))
    exact fun eq => (show (endWord true).testBit 7≠(startWord true).testBit 7 by decide)
      (((B.2.1 7 (by decide)).symm.trans eq).trans (A.2.1 7 (by decide)))
  intro j hj
  by_cases high : 201≤j
  · exact (B.2.2 _ high).trans (A.2.2 _ high).symm
  let i : Fin 31 := ⟨(j-170).toNat,by split at hj <;> omega⟩
  have low : ¬i.val<(if v then 8 else 1) := by
    dsimp [i]
    cases v <;> simp at hj ⊢ <;> omega
  rw [show j=(201:Int)-↑(31:Nat)+i.val by dsimp [i];omega]
  exact (B.2.1 _ i.isLt).trans (((test v i).resolve_right low).trans (A.2.1 _ i.isLt).symm)

theorem twin.fixed177 (t : Nat) :
    frame (twin false) (t+1034240) 177=frame (twin false) t 177 ∧
    frame (twin true) (t+1034240) 177=(!frame (twin true) t 177) := by
  obtain ⟨a,g⟩ := machine.rays true false false
  obtain ⟨b,h⟩ := machine.rays true true false
  have left : a 6=170 := twin.seventh false g
  have right : b 6=177 := twin.seventh true h
  have eq := Direction.synchronous g h 6 (by omega) t
  rw [right] at eq
  exact eq

/-- The controller and both starting magnitudes are unchanged from
the earlier experiment. At every four-block checkpoint the common
physical site holds in the zero case and toggles in the positive case.
Both start at one when the first decrement pulse arrives. -/
theorem separation (n : Nat) :
    (∀ j≠184, twin false j=twin true j) ∧
    epoch (twin false) n 182=true ∧ epoch (twin true) n 182=false ∧
    epoch (twin false) n 177=true ∧ epoch (twin true) n 177=decide (n%2=0) := by
  refine ⟨twin.only,(epoch.control false n).2.2.2.2.1,(epoch.control true n).2.2.2.2.1,?_⟩
  induction n with
  | zero =>
    rw [epoch.time,epoch.time,Nat.mul_zero,Nat.add_zero]
    exact ⟨first31 false (reachTable false),first31 true (reachTable true)⟩
  | succ n ih =>
    rw [epoch.time,epoch.time,Nat.mul_succ,←Nat.add_assoc]
    rw [epoch.time,epoch.time] at ih
    obtain ⟨a,b⟩ := twin.fixed177 (16184+16160*64*n)
    rw [show 16160*64=1034240 by decide,a,b,ih.1,ih.2]
    by_cases even : n%2=0
    · rw [decide_eq_true even,decide_eq_false (by omega : ¬(n+1)%2=0)];decide
    rw [decide_eq_false even,decide_eq_true (by omega : (n+1)%2=0)];decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
