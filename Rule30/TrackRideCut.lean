import Rule30.TrackRidePersistent

/-! Comparing a single cut in the moving prefix with the unedited
runs. The position depends on the relative address, not the data
outside that address. -/
namespace Rule30.TrackRide
open TrackBrake (clock view digit Holds phase iterate)
open TrackGraft (flip)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def pin (b : Bool) : Nat := if b then 0 else 2
def wire (d k p : Nat) : Int := ↑(pivot d)+↑p-↑(clock k)
def cut (x : Row) (d k p : Nat) := flip (run x (clock k)) (wire d k p)
def scar (b r : Bool) (p : Nat) := pulse b r ^^^ (1 <<< p)

variable {x : Row} {d k p t : Nat} {b : Bool}

theorem Line.track (h : Line x d b) (l : k≤2*d+4) :
    run x (clock k) (wire d k 2)=(!b) ∧ run x (clock k) (wire d k 0)=b ∧
    run x (clock k) (wire d k (pin b))=true := by
  rw [wire,wire,wire]
  change tap x d (clock k) ↑(2:Nat)=_ ∧ tap x d (clock k) ↑(0:Nat)=_ ∧ tap x d (clock k) ↑(pin b)=_
  rw [h.bit l 2 (by decide),h.bit l 0 (by decide),h.bit l (pin b) (by cases b <;> decide)]
  cases b <;> cases TrackBrake.phase k <;> decide +kernel

theorem Line.edit (h : Line x d b) (l : clock k+t≤prepare d) (p : Nat) (i : Int) (g : i<37)
    (a : 0≤i) :
    run (cut x d k p) t (↑(pivot d)+i-↑(clock k+t))=
    view (digit (scar b (TrackBrake.phase k) p)) t i := by
  rw [show ↑(pivot d)+i-↑(clock k+t:Nat)=↑(pivot d)-↑(clock k)+i-↑t by omega]
  apply TrackBrake.cone
  intro j s v
  rw [cut,TrackGraft.flip,wire,show ↑(pivot d)-↑(clock k)+j=↑(pivot d)+j-↑(clock k) by omega]
  have m := h.phase k j (by omega) (by omega)
  rw [tap] at m
  rw [m,scar,digit,digit]
  by_cases r : 0≤j
  · simp only [if_pos r,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,
      show p=j.toNat ↔ ↑(pivot d)+j-↑(clock k)=↑(pivot d)+↑p-↑(clock k) by omega]
    split <;> simp_all
  rw [if_neg r,if_neg r,if_neg (by omega)]

theorem Line.read_cut (h : Line x d b) (l : clock k+t≤prepare d) (p i : Nat) (g : i<37) :
    run (cut x d k p) t (↑(pivot d)+↑i-↑(clock k+t))=
    (iterate (scar b (TrackBrake.phase k) p) t % 2^37).testBit i := by
  have v : Holds (digit (scar b (TrackBrake.phase k) p)) 37 (scar b (TrackBrake.phase k) p) := fun _ _ => rfl
  rw [h.edit l p _ (by omega) (by omega),(v.after t).read _ g]

theorem Line.erase (h : Line x d b) (l : k<2*d+4) (p i : Nat) (g : i<37) :
    run (cut x d k p) 84 (wire d (k+1) i)=
      (iterate (scar b (TrackBrake.phase k) p) 84 % 2^37).testBit i := by
  rw [wire,show clock (k+1)=clock k+84 by unfold clock;omega,
    h.read_cut (by unfold clock prepare;omega) p i g]

theorem Line.pass (h : Line x d b) (l : k<2*d+4) :
    run x (clock k) (wire d k (pin b))=true ∧
    run x (clock (k+1)) (wire d (k+1) (pin b))=true ∧
    run (cut x d k (pin b)) 84 (wire d (k+1) (pin b))=false := by
  refine ⟨(h.track (by omega)).2.2,(h.track (by omega)).2.2,?_⟩
  rw [h.erase l _ _ (by cases b <;> decide)]
  cases b <;> cases TrackBrake.phase k <;> decide +kernel

theorem Line.splits (h : Line x d true) :
    let k := 2*d+2
    run x (clock (k+1)) (wire d (k+1) 4)=true ∧
    run (cut x d k 0) 84 (wire d (k+1) 4)=false ∧
    run x (clock (k+1+1)) (wire d (k+1+1) 10)=true ∧
    run (cut x d (k+1) 4) 84 (wire d (k+1+1) 10)=false := by
  dsimp only
  rw [h.erase (by omega) _ _ (by decide),h.erase (by omega) _ _ (by decide)]
  have a := h.bit (k:=2*d+2+1) (by omega) 4 (by decide)
  have c := h.bit (k:=2*d+2+1+1) (by omega) 10 (by decide)
  rw [tap] at a c
  rw [wire,wire,a,c]
  cases TrackBrake.phase (2*d+2+1) <;> cases TrackBrake.phase (2*d+2+1+1) <;> cases TrackBrake.phase (2*d+2) <;>
    decide +kernel

end Rule30.TrackRide
