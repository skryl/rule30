import Rule30.DoubleRelayDuetCarry

/-!
Feed the two adjacent cells and one high guard back into
four distinct stationary device packets, with the entire
western continuation prescribed independently.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
open Two.Feedback Control Rule30.Packet Routing.Op
set_option Elab.async false

def issued (z : Bits) : Five.State :=
  if z.1 then if z.2 then 4 else 3 else if z.2 then 2 else 1
def decode (q : Five.State) : Bits :=
  (decide (q=3 ∨ q=4),decide (q=2 ∨ q=4))
def finish := [461457,140453,140453,140453]
def commands := 23793::finish
def receive (y : Row) := Dense.load commands y

theorem inverse (z : Bits) : decode (issued z)=z := by
  cases z;decide +revert +kernel

private def wide (z : Bits) := if (!z.1) && z.2 then 5 else 6
private def key (z : Bits) := if z.1 then if z.2 then 16 else 28 else if z.2 then 24 else 52
private def plan (z : Bits) : Dense.Steps :=
  if z.1 then
    if z.2 then [(7,"31333"),(9,"13333"),(8,"13333"),(8,"13333")]
    else [(7,"13333"),(6,"31333"),(9,"31333"),(8,"13333")]
  else
    if z.2 then [(7,"13333"),(7,"13333"),(6,"31333"),(9,"31333")]
    else [(8,"13333"),(9,"13333"),(10,"13333"),(10,"33313")]

private theorem valid : commands.all Dense.safe=true := by decide +kernel

set_option maxHeartbeats 12000000 in
private theorem initial (z : Bits) :
    check (Dense.cmd 23793) 3 (number z+4) (wide z) (key z) 10 := by
  unfold check
  cases z;decide +revert +kernel

private theorem last (z : Bits) :
    Five.check (issued z) finish (plan z) (wide z) (key z)=true := by
  cases z;decide +revert +kernel

variable {x y r : Row} {n : Nat}

theorem receivePins (a : Pins x n y) : Pins (receive x) (95+n) (receive y) :=
  Dense.pins valid a

theorem Written.send (a : Written x (receive y)) :
    Five.Held (shift (run x 65) (-350)) y (issued (digits x)) := by
  have u := valid
  rw [commands,List.all_cons,Bool.and_eq_true] at u
  have w : wide (digits x)≤6 := by unfold wide;split <;> decide
  obtain ⟨l,v⟩ := advance (y:=Dense.load finish y) (Dense.shielded u.1) a.1 a.data
    (initial (digits x)) (by change _+2*13≤19+(3+10);omega)
  have t := Five.run_all (ps:=plan (digits x)) u.2 l v (last (digits x))
  have eq : Recurrent.frame (shift (run x 13) (-326)) 4=shift (run x 65) (-350) := by
    funext i
    rw [Three.Cards.recurrent_after,Five.Guarded.after,shift,Ruler.frame,
      show shift (run x 13) (-326)=(fun j => run x 13 (j-326)) by rfl,
      Recurrent.translate,←run_add,shift]
    apply congrArg (run x 65)
    omega
  rw [←eq]
  exact t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
