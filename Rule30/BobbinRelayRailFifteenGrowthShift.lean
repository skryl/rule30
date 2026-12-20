import Rule30.BobbinRelayRailFifteenGrowthFlip

/-!
A 42-ray block changes the pulse alignment by two and complements
the marker. Prefixing it with the last 11 or 13 trits of a pulse
lets two blocks restore the original pulse alignment.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Shift
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def e11 := digits "12121210212"
def e13 := digits "0212121210212"
def tile (a : Trace) := fillTrace a body
def pair := Rec.concat (tile e11) 42 (tile e13)

variable {x : Tape} {n i : Nat} {b : Bool} {a d : Trace}

theorem move (h : At x n (a++Flip.line b i)) (w : Window x n 42 (tile a))
    (z : walk a (tile a) 42=d) (v : d.length=a.length) :
    At x (n+42) (d++(lead++Flip.line (!b) i)) := by
  obtain ⟨g,r⟩ := h.take
  have m : At x (n+42) d := by
    unfold At
    rw [v]
    exact (w.sweep g).trans z
  apply m.extend
  rw [v]; exact flipPass r (Window.restore g w)

theorem aligned (h : At x n (e11++Flip.line b i)) (w : Window x n 84 pair) :
    At x (n+84) (Flip.line b (i+1)) := by
  have wa : Window x n 42 (tile e11) := fun j hj => (w j (by omega)).trans (if_pos hj)
  have wb : Window x (n+42) 42 (tile e13) := by
    intro j hj
    rw [Nat.add_assoc,w _ (by omega),pair,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
  have z1 : walk e11 (tile e11) 42=digits "02121212102" := by decide +kernel
  have z2 : walk e13 (tile e13) 42=digits "0202121212102" := by decide +kernel
  have t : At x (n+42) (e13++Flip.line (!b) i) := move h wa z1 rfl
  have u := move t wb z2 rfl
  rw [Bool.not_not] at u
  exact u

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Shift
