import Rule30.TrackChimeConeTable

/-! The two-clock comparison drives the next visit. This external
algorithm does not use a tap, a phase table or a halting time. -/
namespace Rule30.TrackChime.Cone
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open DoubleRelay.Bobbin.Track hiding frame
open ForwardLoom.Spur
open Walker (Hands)
open Short (Choices)
open Penta.Observer (Ready)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable (p : CTS.Program) (w : Word) (x : Row) (c : Choices)

def due (i : Nat) (v : Hands) :=
  period p w*((v.elapsed+skip (3*i) false)*4096)+70*half p w i

def look (i : Nat) (v : Hands) := inspect x
  (epoch (due p w i v) (half p w i) (c.one i))
  (partner (due p w i v) (half p w i) (c.two i)) (half p w i)

def walk : Nat → Hands
  | 0 => ⟨launch 0 w,limit 0 w⟩
  | i+1 =>
    let v := walk i
    let a := look p w x c i v
    Penta.Observer.advance p i v (a.getD false) a.isNone

def start (i : Nat) := due p w i (walk p w x c i)
def left (i : Nat) := epoch (start p w x c i) (half p w i) (c.one i)
def right (i : Nat) := partner (start p w x c i) (half p w i) (c.two i)
def read (i : Nat) := look p w x c i (walk p w x c i)

theorem stamp {i : Nat} {v : Hands} (h : Ready p w i v) :
    due p w i v=half p w i*digit (line p w i) := by
  let b := body (line p w i)
  have e : v.elapsed+skip (3*i) false=2^(3*i)*(b+4) := by
    rw [h.1,formula,TrackClock.headSkip,Nat.mul_add,Nat.mul_add]
    unfold b
    omega
  have d : (2^(3*i)*(b+4))*4096=2^rank i*(b/2+2) := by
    rw [rank,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
    have z : 2*(b/2)=b := twice _
    exact congrArg (Nat.mul (2^(3*i))) (by rw [show 2^13=8192 from rfl];omega)
  rw [due,e,d,half,←Nat.mul_assoc,Nat.mul_comm 70,←Nat.mul_add]
  unfold digit b
  rfl

theorem capture {i : Nat} {v : Hands} (h : Ready p w i v) :
    look p w (row p w) c i v=(line p w i).head? := by
  rw [look,stamp p w h]
  exact reads p w i _ _ _

theorem ready (i : Nat) : Ready p w i (walk p w (row p w) c i) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [walk]
    rw [capture p w c ih]
    cases g : line p w i with
    | nil =>
      rw [Penta.Observer.advance,if_pos (by decide),Penta.Observer.Ready,HiddenTile.Ivy.Fifo.tick,g]
      have a : launch (3*i) []+2^(3*i)*7=launch (3*i+3) [] := Retry.crossed (3*i) []
      dsimp only
      rw [ih.1,ih.2,g,Nat.mul_succ]
      exact ⟨a,rfl⟩
    | cons b u =>
      rw [Penta.Observer.advance,if_neg (by simp),Penta.Observer.Ready,Walker.symbols p w i b u g]
      rw [show (b::u).head?.getD false=b from rfl]
      rw [Walker.advance]
      dsimp only
      rw [ih.1,ih.2,g,Nat.mul_succ,consLimit]
      refine ⟨(crossed p (3*i) b u).2,?_⟩
      rw [limit,limit,List.length_append]
      omega

theorem actual (i : Nat) :
    read p w (row p w) c i=(line p w i).head? :=
  capture p w c (ready p w c i)

end Rule30.TrackChime.Cone
