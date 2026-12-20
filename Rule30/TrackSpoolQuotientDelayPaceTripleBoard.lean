import Rule30.TrackSpoolQuotientDelayPaceTripleGate
import Rule30.TrackSpoolQuotientDelayPaceChargeQueue

/-!
A single initial weighted bank drives the first three tests.
One symbol slot has weight 1 and all subsequent weights are multiples
of 32. There is no reload, extra launch or modification during the run.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Triple
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open LampStop.Octave.Half (parity)
open LampStop.Octave.Half.Band (Idle Pair)
open Charge (large)
open Charge.Queue (baseTime data)
open Order (Word binary)
open Ruler (frame)
set_option maxHeartbeats 4000000

def core (j : Int) := j-428
def port (j : Int) := core j-5
def pin (j : Int) := j-156
def board (x : Row) (j : Int) (v : Code) :=
  Halve.board (prep x (j-164) (age v)) j v
def load (x : Row) (j : Int) (b : Bool) (w : Word) := board x j (data b w)
def shot (w : Word) := atTime (baseTime w.length) (binary w)
def start (b : Bool) (w : Word) := shot w+wait b

def Departure (y : Row) (j : Int) (A r : Nat) :=
  Idle (drive A) y (core j) r ∧
  ¬Pair (drive A) (frame y r) (core j) r

theorem exterior (x : Row) (j : Int) (v : Code) :
    (∀i,i<port j → board x j v i=x i) ∧
    ∀i,top j v+2521≤i → board x j v i=false := by
  have e := Halve.exterior (prep x (j-164) (age v)) j v
  refine ⟨?_,e.2⟩
  intro i l
  unfold port core at l
  rw [board,e.1 _ (by omega),prep,if_neg (by omega),if_neg (by omega)]

variable {v : Code} {q : Nat} {b d e f : Bool}

theorem prepared (x : Row) (j : Int) (h : Halve.value v=b.toNat+32*q) :
    let y := board x j v
    let t := atTime (age v) q
    Ready (frame y t) (core j) q b ∧ Idle (drive (age v)) y (core j) t := by
  let y := board x j v
  let t := atTime (age v) q
  let west := prep x (j-164) (age v)
  have d : Halve.time v=t := by
    unfold Halve.time t atTime
    rw [h]
    cases b <;> simp <;> omega
  have c : parity (Halve.value v)=b := by
    rw [parity,h,show (b.toNat+32*q)%2=b.toNat by cases b <;> simp <;> omega]
    cases b <;> decide
  have z := (Halve.quotient west j v).1
  have f := large west j v
  rw [d] at z
  rw [d,c] at f
  obtain ⟨u,g,a⟩ := stocked (Halve.exterior west j v).1 z
  have i := extend a g
  rw [rail,arrived] at i
  dsimp only
  rw [show core j=j-164-264 by unfold core;omega]
  refine ⟨⟨u,?_,?_⟩,g⟩
  · rw [Int.sub_add_cancel]
    exact f
  · rw [rail,show 1088*(q%8)%8704=1088*(q%8) by omega]
    exact i

theorem low (d e : Bool) (w : Word) :
    binary (d::e::w)%8=4*(parity (binary w)).toNat+2*e.toNat+d.toNat := by
  have a : (parity (binary w)).toNat=binary w%2 := by
    unfold parity
    by_cases h : binary w%2=1
    · rw [decide_eq_true h,Bool.toNat_true,h]
    rw [decide_eq_false h,Bool.toNat_false];omega
  rw [a,binary,binary]
  cases d <;> cases e <;> simp <;> omega

theorem contact (x : Row) (j : Int) (b d e : Bool) (w : Word) :
    let v := d::e::w
    let y := load x j b v
    let r := start b v
    frame y (shot v) (pin j)=b ∧ Departure y j (baseTime v.length) r ∧
      Strip (frame y r) (port j) 21 (window b d e (parity (binary w))) := by
  let v := d::e::w
  obtain ⟨c,a⟩ := prepared x j (Charge.Queue.code b v).2.2.2
  rw [(Charge.Queue.stable b v).1] at c a
  refine ⟨?_,c.go.extend a,?_⟩
  · rw [show pin j=core j+272 by unfold pin core;omega]
    exact c.live
  rw [start,Ruler.add]
  exact c.go.joint (low d e w)

theorem erase (x : Row) (j : Int) (d e : Bool) (w : Word) :
    let v := d::e::w
    let y := load x j true v
    let u := frame y (shot v)
    let z := put u (pin j) false
    u (pin j)=true ∧ z (pin j)=false ∧ (∀i,i≠pin j → z i=u i) ∧
    Out u (core j) (binary v) true ∧ Out z (core j) (binary v) false ∧
    Strip (frame z 180) (port j) 21 (window false d e (parity (binary w))) := by
  let v := d::e::w
  have c := (prepared x j (Charge.Queue.code true v).2.2.2).1
  rw [(Charge.Queue.stable true v).1] at c
  dsimp only
  rw [show pin j=core j+272 by unfold pin core;omega]
  refine ⟨c.live,by rw [put,if_pos rfl],?_,c.go,c.erase,c.erase.joint (low d e w)⟩
  intro i l
  rw [put,if_neg l]

theorem live (x : Row) (j : Int) (b d e : Bool) (w : Word) :
    let v := d::e::w
    let y := load x j b v
    let r := start b v
    let s := r+pause d
    let u := r+arm d
    frame y (shot v) (pin j)=b ∧
    frame y r (port j+4)=(!d) ∧ Two (frame y r) (port j) d ∧
    frame y (s+1) (port j+1)=e ∧ frame y u (port j+1)=(!e) ∧
    Three (frame y u) (port j) e (parity (binary w)) ∧
    frame y (u+(span e+4)) (port j)=parity (binary w) := by
  obtain ⟨a,_,h⟩ := contact x j b d e w
  obtain ⟨c,t,g,l⟩ := early h
  have m := normal h
  dsimp only
  rw [Nat.add_assoc _ (pause d) 1,Ruler.add _ _ (pause d+1),Ruler.add _ _ (arm d)]
  refine ⟨a,c,t,g,l,m,?_⟩
  rw [Ruler.add,Ruler.add _ _ (arm d)]
  exact m.2

end Rule30.TrackSpool.Quotient.Delay.Pace.Triple
