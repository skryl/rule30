import Rule30.TrackSpoolQuotientDelayPaceChargeRead

/-!
A complete board with one initial data bank, one divider and one
conditional write. The input delay has low bit b and the tail q above
four reserved zeros. The output delay in 68-tick units is 16*q+b.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open LampStop.Octave.Half (parity)
open LampStop.Octave.Half.Band (Idle Pair Flight)
open Ruler (frame)
set_option maxHeartbeats 4000000

def port (j : Int) := j-712
def pin (j : Int) := j-156
def written (q : Nat) (b : Bool) := 16*q+b.toNat
def date (A q : Nat) (b : Bool) := 549+68*(A+written q b)
def board (x : Row) (j : Int) (v : Code) :=
  Halve.board (prep x (j-164) (age v)) j v

theorem lag (A q : Nat) (b : Bool) : atTime A q+wait b=date A q b := by
  unfold atTime wait date written
  omega

theorem exterior (x : Row) (j : Int) (v : Code) :
    (∀i,i<port j-1 → board x j v i=x i) ∧
    ∀i,top j v+2521≤i → board x j v i=false := by
  have e := Halve.exterior (prep x (j-164) (age v)) j v
  refine ⟨?_,e.2⟩
  intro i l
  unfold port at l
  rw [board,e.1 _ (by omega),prep,if_neg (by omega),if_neg (by omega)]

variable {v : Code} {q : Nat} {b : Bool}

theorem prepared (x : Row) (j : Int) (h : Halve.value v=b.toNat+32*q) :
    let y := board x j v
    let t := atTime (age v) q
    Ready (frame y t) (port j) q b ∧ Idle (drive (age v)) y (port j) t := by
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
  have i := outer a g
  rw [rail,arrived] at i
  dsimp only
  rw [show port j=j-164-548 by unfold port;omega]
  refine ⟨⟨u,?_,?_⟩,g⟩
  · rw [Int.sub_add_cancel]
    exact f
  · rw [rail,show 1088*(q%2)%2176=1088*(q%2) by omega]
    exact i

theorem charge (x : Row) (j : Int) (h : Halve.value v=b.toNat+32*q) :
    let y := board x j v
    let t := atTime (age v) q
    let r := date (age v) q b
    frame y t (pin j)=b ∧
    Flight (drive (age v)) y (port j) r 8 62 ∧
    ¬Pair (drive (age v)) (frame y r) (port j) r ∧
    Read (frame y r) (port j) (parity q) := by
  obtain ⟨c,d⟩ := prepared x j h
  obtain ⟨a,k⟩ := c.go.extend d
  dsimp only
  rw [←lag,show pin j=port j+556 by unfold pin port;omega]
  refine ⟨c.live,a,k,?_⟩
  rw [Ruler.add]
  exact c.go.read

theorem cause (x : Row) (j : Int) (h : Halve.value v=1+32*q) :
    let y := board x j v
    let t := atTime (age v) q
    let z := frame y t
    let a := put z (pin j) false
    z (pin j)=true ∧ a (pin j)=false ∧ (∀i,i≠pin j → a i=z i) ∧
    Out z (port j) q true ∧ Out a (port j) q false ∧
    t+471=date (age v) q true ∧ t+403=date (age v) q false ∧
    Read (frame z 471) (port j) (parity q) ∧ Read (frame a 403) (port j) (parity q) := by
  have c := (prepared (b:=true) x j h).1
  dsimp only
  rw [show pin j=port j+556 by unfold pin port;omega]
  refine ⟨c.live,by rw [put,if_pos rfl],?_,c.go,c.erase,
    lag _ _ true,lag _ _ false,c.go.read,c.erase.read⟩
  intro i l
  rw [put,if_neg l]

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge
