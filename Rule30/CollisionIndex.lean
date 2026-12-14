import Rule30.CollisionRoute

/-!
An independent memory indexed by the result of a computation inside
the orbit. Each extra 60 ticks causes the reader to pass one extra word
before the first marker reaches the stationary detector.
-/
namespace Rule30.Collision.Index
open Packet Plan.Packed Ruler Weighted
open Chain (Pair quietTape on)
open Address (FirstAt)

def memory (v : List Bool) := v.map (fun b => (false,b))

/-- The padding keeps the detector in the quiet region during the
computation. Its length uses only an upper bound on the running time. -/
def guards (T : Nat) := T/20+2

def tape (T : Nat) (v : List Bool) := List.replicate (guards T) Address.blank ++ memory v

def origin (T : Nat) (cs : List Op) : Int := 12+60*↑(guards T)+↑(cells cs)-↑T

def load (T : Nat) (cs : List Op) (v : List Bool) : Row :=
  Route.load (origin T cs) (tape T v) cs 1

def tick (T k : Nat) := T+96*guards T+156*k

theorem quiet (T : Nat) (v : List Bool) : quietTape (tape T v) := by
  intro p h
  rcases List.mem_append.mp h with a|a
  · rw [(List.mem_replicate.mp a).2];rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
  rfl

theorem address (T : Nat) (cs : List Op) (u v : List Bool) (d : Bool) :
    Has (load T cs (u++d::v)) (12-↑(T+96*guards T)-156*↑(u.length+1))
      156 (Chain.block (false,d)) := by
  let w := List.replicate (guards T) Address.blank ++ memory u
  have h := Route.base (Route.prepare (origin T cs) (tape T (u++d::v)) cs 1).1
  rw [show tape T (u++d::v)=w++memory (d::v) by
    simp [tape,memory,w,List.append_assoc]] at h
  have s := Chain.cut w (memory (d::v)) h
  have e : w.length = guards T + u.length := by simp [w,memory]
  rw [show 12-↑(T+96*guards T)-156*↑(u.length+1)=origin T cs-↑(cells cs)-156*↑w.length-156 by
    unfold origin;omega]
  unfold load;rw [show tape T (u++d::v)=w++memory (d::v) by simp [tape,memory,w,List.append_assoc]]
  exact s.1

theorem tails (T : Nat) (cs : List Op) (v : List Bool) (i : Int) :
    (i < 12-↑(T+96*guards T)-156*↑v.length →
      load T cs v i = background (i-(12-↑(T+96*guards T)-156*↑v.length))) ∧
    (origin T cs+16 ≤ i → load T cs v i = background (i-(origin T cs+16))) := by
  have z := Route.tails (origin T cs) (tape T v) cs 1 i
  rw [show origin T cs-↑(cells cs)-156*↑(tape T v).length =
     12-↑(T+96*guards T)-156*↑v.length by
       simp only [origin,tape,memory,List.length_append,List.length_replicate,List.length_map];omega] at z
  exact z

/-- The program supplies the address by its duration. Every earlier
tick has a negative detector reading, including the entire program. -/
theorem select (T : Nat) (cs : List Op) (u v : List Bool)
    (final : result 1 cs=1) (extra : duration 1 cs=T+60*u.length) (bound : 60*u.length≤T) :
    let x := load T cs (u++v)
    let t := tick T u.length
    FirstAt x 12 t ∧ Chain.Tape (run x t) 12 (memory v) := by
  obtain ⟨h,reg⟩ := Route.prepare (origin T cs) (tape T (u++v)) cs 1
  have before := Route.base h
  have off := quiet T (u++v)
  obtain ⟨after,marker⟩ := Route.execute h off reg
  let n := guards T + u.length
  have enough : n ≤ (tape T (u++v)).length := by simp [tape,n,memory,Nat.add_assoc]
  rw [final] at marker
  obtain ⟨remaining,hit,earlier⟩ := Address.transit after off marker n enough
  let w := List.replicate (guards T) Address.blank ++ memory u
  have rem : (tape T (u++v)).drop n = memory v := by
    rw [show tape T (u++v)=w++memory v by simp [w,tape,memory,List.append_assoc],
      show n=w.length by simp [w,n,memory],List.drop_left]
  have at0 : origin T cs+↑(duration 1 cs)-↑(cells cs)-60*↑n=12 := by
    unfold origin n;omega
  have clock : tick T u.length = duration 1 cs+96*n := by unfold n tick;omega
  rw [at0] at remaining hit earlier
  rw [rem] at remaining
  dsimp only
  rw [clock,run_add]
  refine ⟨⟨by rw [run_add];exact hit,?_⟩,remaining⟩
  intro s hs
  by_cases first : s<duration 1 cs
  · exact Address.clean before off s 12 (by unfold origin guards;omega)
  rw [show s=duration 1 cs+(s-duration 1 cs) by omega,run_add]
  exact earlier _ (by omega)

theorem lookup (T : Nat) (cs : List Op) (u v : List Bool) (d : Bool)
    (final : result 1 cs=1) (extra : duration 1 cs=T+60*u.length) (bound : 60*u.length≤T) :
    let x := load T cs (u++d::v)
    let t := tick T u.length
    FirstAt x 12 t ∧ run x t (-110) = d ∧ run x t (-102) = (!d) ∧
      run x (t+82) (-21) = true ∧ run x (t+82) (-20) = d ∧
      run x (t+82) (-19) = false ∧ run x (t+83) (-20) = (!d) := by
  obtain ⟨first,rem⟩ := select T cs u (d::v) final extra bound
  dsimp only
  rw [run_add _ _ 82,run_add _ _ 83]
  exact ⟨first,Address.sense (w:=memory v) rem first.1⟩

end Rule30.Collision.Index
