import Rule30.DoubleRelayBalanceLocate

/-!
Direct simultaneous PC and counter observations during cancellation.
One fixed upper search bound works throughout. Each additional bit of
precision reads one more fixed ray, with calibration by the local PC.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler Arithmetic
open Contact (center distance)

def wait (t : Nat) : Transform := fun v => bits (frame (mount v) t)
def inspect (x : Row) (k w : Nat) : Config PC :=
  let v := center x k
  let r := distance x k/512
  if v 4 then start r (clock.decode id (bits v) w)
  else ⟨if v 20 then .last else .second,r,clock.decode (wait 2) (bits v) w⟩
def exit (r y : Nat) : Config PC := ⟨if r=0 then .last else .second,r-1,y⟩

private theorem cancel (a b c : Bool) : (a ^^ c ^^ (b ^^ c))=(a ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem waitLaw (t : Nat) : Unitriangular (wait t) := by
  intro u v i h
  have g : ∀ j, loc i+t-↑t<j → mount u j=mount v j := by
    intro j hj
    unfold mount
    split
    · rw [h _ (by unfold loc at hj;omega)]
    rfl
  have s := Routing.Op.edge _ _ t (loc i+t) g
  rw [Int.add_sub_cancel,mount,mount,if_pos (by unfold loc;omega),if_pos (by unfold loc;omega),
    show (-1-loc i).toNat=i by unfold loc;omega,cancel] at s
  unfold wait bits
  rw [cancel]
  exact s

theorem intermediate (t y w : Nat) :
    clock.decode (wait t) (bits (frame (load y) t)) w=y%2^w := by
  apply clock.read (waitLaw t)
  intro i _
  change _=wait t (iterate retreat y Odometer.blank) _
  rw [state,wait,exact (loaded y)]

variable {x u : Row} {r k y : Nat}

theorem Dock.bits (h : Dock x u r) : Balance.bits x=Balance.bits u := by
  funext i
  rw [Balance.bits,Balance.bits,h.input _ (by unfold loc;omega)]

theorem Dock.bitsExit (h : Dock x u r) : Balance.bits (frame x 2)=Balance.bits (frame u 2) := by
  funext i
  rw [Balance.bits,Balance.bits,h.lower.flow 2 _ (by unfold loc Contact.aim;omega)]

theorem Dock.read (h : Dock x (load y) r) (ok : 512*r+2≤k) (w : Nat) :
    inspect (Contact.place x r) k w=start r (y%2^w) ∧
    inspect (run (Contact.place x r) 2) k w=exit r (y%2^w) := by
  obtain ⟨e,f⟩ := h.locate ok
  obtain ⟨d,g⟩ := h.locateExit ok
  have o : Contact.Output x (low (load y)) (Machine.high (load y)) (decide (r=0)) := by
    simpa only [Contact.revise,Bool.false_eq_true,if_false,Bool.xor_false] using
      Contact.gate h.window false
  constructor
  · rw [inspect,f,e,if_pos o.1,h.bits,digits,show 512*r/512=r by omega]
  rw [inspect,g,d,o.2.2.1,if_neg (by decide),o.2.2.2.1,h.bitsExit,intermediate]
  simp [exit]

theorem observed (x y i k w : Nat) (a : i≤x) (b : i≤y) (ok : 512*x+2≤k) :
    inspect (run (seed x y) (512*i)) k w=start (x-i) ((y-i)%2^w) ∧
    inspect (run (seed x y) (512*i+2)) k w=exit (x-i) ((y-i)%2^w) := by
  have h := (setup (loaded y) x).iter i a
  change Dock _ (remain i y) _ at h
  rw [remainOld _ _ b] at h
  rw [seed,run_add,Contact.posted _ _ _ a]
  exact h.read (by omega) w

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
