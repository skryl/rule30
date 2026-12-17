import Rule30.BobbinParityResult

/-! A finite right-blank moving window before the periodic wall reaches a stationary eight-cell receiver. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def seed := 422849865628114

theorem recover {a : Int} {q : Nat}
    (h : Top (frame x t) a (walk q t))
    (u : ∀ i : Nat,k≤i → x (a+↑i)=false) (l : q<2^k) :
    Top x a q := by
  have f (p : Nat) : ∀ i : Nat,k≤i+p → x (a+↑i)=q.testBit i := by
    induction p with
    | zero =>
      intro i g
      change k≤i at g
      rw [u i g,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l
        (Nat.pow_le_pow_right (by decide) g))]
    | succ p ih =>
      intro i g
      apply Classical.byContradiction
      intro e
      have z : Rightmost x (Pin.pattern a q) (a+↑i) := by
        refine ⟨by rw [Pin.top];exact e,?_⟩
        intro j v
        rw [show j=a+↑(j-a).toNat by omega,ih _ (by omega),Pin.top]
      exact (Ruler.front z t).1 ((h i).trans (((Pin.top _ _).run t) i).symm)
  exact fun i => f k i (by omega)

theorem before (n : Nat) :
    Top (frame (Crossing.load n true true) (due n-48)) (Echo.front 11) seed := by
  have l := (Crossing.appointment n).1
  apply recover (k:=49) (t:=48) _ _ (by decide +kernel)
  · rw [←Ruler.add,show due n-48+48=due n by omega]
    have h := (Echo.anchored n).higher 10
    rwa [show Echo.front 21+↑(10:Nat)=Echo.front 11 by decide,
      show Echo.band >>> 10=walk seed 48 by decide +kernel] at h
  intro i h
  rw [←physical,Crossing.view]
  apply Crossing.stillBlank
  unfold point Crossing.base Echo.front
  omega

theorem preamble (n : Nat) (l : s≤48) (h : t+s=due n) (j : Nat) :
    actual n t (-11+↑j)=(walk seed (48-s)).testBit (s+j) := by
  have e : Top (frame (Crossing.load n true true) t) (Echo.front 11) (walk seed (48-s)) := by
    have b := (before n).run (48-s)
    have g := (Crossing.appointment n).1
    rwa [←Ruler.add,show due n-48+(48-s)=t by omega] at b
  rw [←physical] at e
  have f := e (s+j)
  rw [Crossing.view,show point n t (Echo.front 11+↑(s+j:Nat))= -11+↑j by
    unfold point Crossing.base Echo.front;omega] at f
  exact f

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus
