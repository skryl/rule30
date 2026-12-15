import Rule30.MotorEchoAlarm

/-! The counter, commands, zero branch, and changing distance to
the first marker appear on the same orbit as the final return. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
open Ruler (frame)
open Rotor.Front (shift)
open Rotor.Front.Pair

variable (p : Program) (n d t c : Nat) {k : Nat}

def stage (k : Nat) := start n d t+Compass.base k

theorem visible (i : Int) (hi : -(d:Int)-940*(↑n-↑k)<i) :
    run (seed p n d t c) (820*k) (stage n d t k+i)=
      Compass.checkpoint (source p c) k i := by
  have r := preserved p n d t c (820*k) (start n d t+i-940*↑k) (by unfold start;omega)
  rw [frame,show start n d t+i-940*↑k+↑(820*k:Nat)=stage n d t k+i by
    unfold stage Compass.base;omega,
    show start n d t+i-940*↑k-start n d t=i+ -940*↑k by omega] at r
  exact r

theorem physical (hd : 1≤d) (le : k≤n) :
    Compass.Record (Compass.count p c k)
      (shift (run (seed p n d t c) (820*k)) (stage n d t k)) := by
  apply (active p c k).1.copy
  intro i hi
  rw [shift,Int.add_comm]
  exact visible p n d t c (k:=k) _ (by omega)

theorem test (hd : 1≤d) (le : k≤n) :
    run (seed p n d t c) (820*k) (stage n d t k+3)=decide (Compass.count p c k=0) := by
  have a := (physical p n d t c hd le).zero
  rwa [shift,Int.add_comm] at a

theorem command (lt : k<n) :
    run (seed p n d t c) (820*k) (stage n d t k-1)=(!p k) := by
  rw [←Int.add_neg_one,visible p n d t c (k:=k) _ (by omega)]
  exact (active p c k).command

theorem feedback (hd : 1≤d) (lt : k<n) :
    let x := seed p n d t c
    run x (820*(k+1)) (stage n d t (k+1)+3)=
      (run x (820*k) (stage n d t k+3) ^^ !run x (820*k) (stage n d t k-1)) := by
  dsimp only
  rw [test _ _ _ _ _ hd lt,test _ _ _ _ _ hd (Nat.le_of_lt lt),command _ _ _ _ _ lt,
    Compass.count,Compass.update]
  by_cases e : Compass.count p c k=0 <;> cases a : p k <;> simp [e]

theorem distance (hd : 1≤d) (le : k≤n) (ne : Compass.count p c k≠0) :
    let z := run (seed p n d t c) (820*k)
    let m := Compass.count p c k
    (∀ i : Int, 0≤i → i<202*↑m-5 → z (stage n d t k+i)=Compass.stock 0 i) ∧
    z (stage n d t k+(202*↑m-2))=false ∧ Compass.stock 0 (202*↑m-2)=true := by
  have h := physical p n d t c hd le
  have a := h.positive ne
  rw [shift,Int.add_comm] at a
  refine ⟨?_,a⟩
  intro i lo hi
  have e := h.1 i lo (by rw [Compass.gap,if_neg ne];exact hi)
  rwa [shift,Int.add_comm] at e

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
