import Rule30.BobbinEchoChecks

/-! The rank locations and six unperturbed prefixes hold under an arbitrarily delayed alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

theorem marked (n : Nat) {v : Nat}
    (h : Top (frame (Crossing.load n true true) (due n)) (front d) v)
    (u : walk v (256*2^r)=(v ^^^ 1)) : (carrier n).tap r=front d := by
  have e := Ruler.front ((carrier n).change r) (due n)
  change Rightmost (frame (frame (Crossing.load n true true) (256*2^r)) (due n))
    (frame (Crossing.load n true true) (due n)) _ at e
  rw [←Ruler.add,Nat.add_comm,Ruler.add] at e
  exact e.unique (h.changed u)

theorem tap11 (n : Nat) : (carrier n).tap 11=front 13 := marked n (mid n) step11

theorem tap15 (n : Nat) : (carrier n).tap 15=front 21 := marked n (anchored n) step15

theorem taps (n : Nat) (k : Fin 6) : (carrier n).tap (rank k)=front (lag k) := by
  have q : (rank k=4 ∧ lag k=0) ∨ (rank k=11 ∧ lag k=13) ∨ (rank k=15 ∧ lag k=21) := by
    decide +revert +kernel
  rcases q with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;> rw [e,f]
  · exact Crossing.tapped _ _ _
  · exact tap11 _
  exact tap15 _

theorem turned (n t u r d : Nat) (g : (carrier n).tap r=front d)
    (m : (carrier n).P*2^r=u) :
    Rightmost (frame (Crossing.load n true true) (t+u))
      (frame (Crossing.load n true true) t) (front d) := by
  have h := Ruler.front ((carrier n).change r) t
  rw [g,Queue.Fast.Clock.row,m,←Ruler.add,Nat.add_comm u] at h
  exact h

theorem half (n t : Nat) :
    Rightmost (frame (Crossing.load n true true) (t+8388608))
      (frame (Crossing.load n true true) t) (front 21) :=
  turned n t 8388608 15 21 (tap15 n) (by change 256*2^15=8388608;decide +kernel)

theorem full (n t : Nat) (i : Int) (l : front 21≤i) :
    frame (Crossing.load n true true) (t+16777216) i=frame (Crossing.load n true true) t i := by
  have g := half n (t+8388608)
  have h := half n t
  rw [show t+16777216=t+8388608+8388608 by omega]
  by_cases e : front 21=i
  · subst i
    rw [Bool.eq_not_of_ne g.1,Bool.eq_not_of_ne h.1,Bool.not_not]
  exact (g.2 _ (by omega)).trans (h.2 _ (by omega))

theorem repeated (n t m : Nat) (i : Int) (l : front 21≤i) :
    frame (Crossing.load n true true) (t+16777216*m) i=frame (Crossing.load n true true) t i := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,full _ _ _ l,ih]

theorem atDate (n : Nat) (k : Fin 6) :
    Top (actual (delay n) (date k)) (site (delay n) (date k) 21) (code k) := by
  have h := (anchored (delay n)).run (stamp k)
  rw [←Ruler.add,timeShift,snapshots] at h
  intro i
  have u := h i
  rw [repeated _ _ _ _ (by omega),←physical,Crossing.view] at u
  rw [show site (delay n) (date k) 21+↑i=point (delay n) (date k) (front 21+↑i) by
    unfold site point;omega]
  exact u

theorem value (n : Nat) (k : Fin 6) : actual (delay n) (date k) (loc n k)=raw k := by
  have h := atDate n k (index k)
  rw [show site (delay n) (date k) 21+↑(index k)=loc n k by
    unfold loc site point;rw [←endpoint];omega] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
