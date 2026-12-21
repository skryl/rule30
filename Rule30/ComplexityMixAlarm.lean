import Rule30.ComplexityJoinAlarm
import Rule30.ComplexityMixCollect

/-!
All directed graphs at fixed size and endpoints use the same
stationary alarm and literal stencil. Each parity program occurs
just once. The mask choice is nonuniform as in Mix.cover.
-/
namespace Rule30.Complexity.Uniform.Mix.Collect
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive (Pin Plan load)
open Parity (Program)
open SelectMap (Script)
set_option maxHeartbeats 4200000
set_option maxRecDepth 9600
set_option Elab.async false
variable {α β : Type} {n b d k : Nat}

open HiddenTile.Restart (Past)
open Rotor.Cap (detector)
open SelectMap.Receiver (board stop bound)
open Reach (Path)

theorem detects (v : α → Bool) (f : β → Program α) (l : List β) :
    detector.eventually (board v (roll f l)) ↔ ∃i∈l,(f i).value v=true := by
  rw [SelectMap.Receiver.alarm]
  change SelectMap.execute v (roll f l) (state false)≠2 ↔ _
  rw [running,Bool.false_or,←List.any_eq_true]
  cases l.any (fun i=>(f i).value v) <;> decide

theorem lanes (f : Fin k → Trial n b) (r : Fin b) (x z : Fin n) (d : Nat) (g : Graph n) :
    detector.eventually (board g (roll (tasks f r x z d) (grid k b))) ↔
      ∃i,test (pack x r) z (2^d) (f i) g=true := by
  rw [detects]
  have p := result f r x z d g
  dsimp only at p
  rwa [read,answer,List.any_eq_true] at p

def price (n d : Nat) := 10*(6*(n*(d+1)))^d
def calls (n d : Nat) := (n*n+1)*(d+1)
def delay (n d : Nat) := 67486+34*((565*price n d+1299)*calls n d)
def east (n d : Nat) := 38122+(9586*price n d+22050)*calls n d

theorem resources (f : Fin (n*n+1) → Trial n (d+1)) (x z : Fin n) :
    let w := roll (tasks f 0 x z d) (grid (n*n+1) (d+1))
    stop w≤delay n d ∧ bound w≤east n d := by
  let w := roll (tasks f 0 x z d) (grid (n*n+1) (d+1))
  have p := SelectMap.Receiver.adjust w
  have j : SelectMap.Receiver.pad w<20 := Nat.mod_lt _ (by decide)
  obtain ⟨a,b⟩ := total (tasks f 0 x z d) (grid (n*n+1) (d+1))
    (k:=price n d) (fun i=>Parity.length _ _ _ _ _)
  rw [grid_size] at a b
  change SelectMap.width w=_ at a
  change SelectMap.charge w=_ at b
  change stop w≤_ ∧ bound w≤_
  unfold stop Capped.stop bound Rotor.Terminal.origin SelectMap.Receiver.wall delay east calls
  omega

theorem occurrence (x z : Fin n) (h : n≤2^d) :
    ∃(a : Int → Pin (Arc n)) (t : Nat), t≤delay n d ∧ ∀g : Graph n,
      let y : Row := fun i=>load g (a i)
      Past y (-4*↑t) ∧ (∀i : Int,↑(east n d)<i → y i=false) ∧
      (detector.eventually y ↔ Path g x z) ∧
      (Path g x z → ∃j, j+48=t ∧ detector.fires (Rule30.run y j) ∧
        ∀s<j, ¬detector.fires (Rule30.run y s)) := by
  obtain ⟨f,u⟩ := cover (0 : Fin (d+1)) x z h (by rw [Nat.pow_succ,Nat.mul_comm];exact Nat.le_refl _)
  let w := roll (tasks f 0 x z d) (grid (n*n+1) (d+1))
  have e : bound w≤east n d := (resources f x z).2
  refine ⟨SelectMap.Receiver.stencil w,stop w,(resources f x z).1,?_⟩
  intro g
  obtain ⟨a,b⟩ := SelectMap.Receiver.fixed g w
  have l : detector.eventually (board g w) ↔ Path g x z := (lanes f 0 x z d g).trans (u g)
  refine ⟨a,fun i q=>b i (by omega),l,fun p=>?_⟩
  exact SelectMap.Receiver.first _ _ ((SelectMap.Receiver.alarm g w).mp (l.mpr p))

end Rule30.Complexity.Uniform.Mix.Collect
