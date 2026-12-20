import Rule30.BobbinRelayRailFifteenMachine

/-!
Observe an accumulated count on a single forward orbit. The date
and site only depend on the order index and the queried threshold.
Each comparison is valid through the end marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Accumulate
open RingScan Carry Shadow.Control Counter
set_option Elab.async false

def budget (j : Nat) := pos (j+1)
def offset (j r : Nat) := 465*j+(15*r+1)
def time (j r : Nat) := date (budget j) (offset j r)
def place (j r : Nat) : Int := ↑(time j r)-↑(pos j-1 : Nat)
def output (p : Orders) (j r : Nat) :=
  run (row (seed p)) (time j r) (place j r)

variable {p : Orders} {j r : Nat}

theorem bound (p : Orders) (j : Nat) : value p j≤j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [value,Order.step]
    have u := ((p j).table (p j).a (p j).b).isLt
    omega

theorem sampled (ok : Legal p j) (l : r≤value p j) :
    output p j r=(value p j != r) := by
  have e := (runAll ok).current
  rw [show pos j=pos j-1+1 by unfold pos;omega] at e
  have g := read e l
  rw [←passes_add] at g
  have a := bound p j
  have h := observe (seed p) (budget j) (offset j r) (pos j-1)
    (by unfold budget offset pos;omega) (by unfold budget pos;omega)
  simpa only [output,place,time,atTime,Cascade.frame,Int.zero_add] using h.trans g

theorem ordered (j r s : Nat) (l : s≤j+1) : time j r<time (j+1) s := by
  have h : time j r≤time j 0 := by unfold time date offset;omega
  apply Nat.lt_of_le_of_lt h
  rw [time,time,show offset (j+1) s=offset j 0+(465+15*s) by unfold offset;omega]
  exact (Rec.elapsed (fun _ => false) _ _ _ _ 0 (by unfold budget pos offset;omega)
    (by unfold budget pos;omega) (by unfold budget pos;omega)).1

theorem nonzero (ok : Legal p j) : output p j 0=(value p j != 0) :=
  sampled ok (Nat.zero_le _)

/-- A single unedited orbit samples the changing register and the
actual future order bits at consecutive physical ticks. -/
theorem unread (ok : Legal p j) (t : Nat) (l : t<4032) :
    run (row (seed p)) (time j 0+1) (↑(time j 0+1 : Nat)-↑(pos j+t : Nat)) =
      layout (p j).block t := by
  have a := (runAll ok).orders j (Nat.le_refl _)
  have w : extent (p j).block=4032 := width _ _ _
  have g := a t (by rwa [w])
  have e : time j 0+1=date (budget j) (465*j) := by
    have r := Nat.lt_two_pow_self (n:=budget j)
    have b : 465*j+1≤budget j := by unfold budget pos;omega
    unfold time date offset;omega
  rw [e]
  have v := observe (seed p) (budget j) (465*j) (pos j+t)
    (by unfold budget pos;omega) (by unfold budget pos;omega)
  simpa only [atTime,Cascade.frame,Int.zero_add] using v.trans g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Accumulate
