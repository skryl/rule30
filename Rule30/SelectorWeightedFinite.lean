import Rule30.SelectorWeightedBinary

/-!
Discard every site beyond the last useful ray. Evolution in a moving
frame is triangular. This makes the initial condition finite without
changing even one tick of any retained ray, including all input pins.
-/
namespace Rule30.Selector.Weighted
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s a : Tape} {n i j k m u r : Nat} {b c d : Bool} {w : List Nat}
open Grid.Revisit.Visit
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (western)
open Quad.Pulse.Beat.Toggle.Meet (fence)

def boardTape (w : List Nat) (a s : Tape) (r : Nat) : Tape :=
  fun j => if j≤cut w+r then seed w a (Reset.setup s) j else false

def finite (w : List Nat) (a s : Tape) (r : Nat) : Row :=
  RingScan.row (boardTape w a s r)

theorem blank (w : List Nat) (a s : Tape) (r : Nat) {p : Int}
    (e : p < -↑(cut w+r:Nat) ∨ 0<p) : finite w a s r p=false := by
  rw [finite,RingScan.row]
  split
  · rfl
  exact if_neg (by omega)

theorem kept (w : List Nat) (a s : Tape) (r : Nat) {p : Int}
    (e : -↑(cut w+r:Nat)≤p) : finite w a s r p=board w a s p := by
  rw [finite,board,RingScan.row,RingScan.row,boardTape]
  split
  · rfl
  exact if_pos (by omega)

theorem fixedWire (w : List Nat) (s : Tape) (r : Nat) (p : Int) :
    Wire (wire w p) (fun a => finite w a s r p) := by
  by_cases h : -↑(cut w+r:Nat)≤p
  · simp only [kept _ _ _ _ h]
    exact wired _ _ _
  have z : wire w p=none := by
    cases c : wire w p with
    | none => rfl
    | some j =>
      obtain ⟨l,t⟩ := wire_eq.mp c
      have q := contained w l
      omega
  rw [z]
  exact fun a b => (blank _ a _ _ (.inl (by omega))).trans (blank _ b _ _ (.inl (by omega))).symm

theorem input (w : List Nat) (a s : Tape) (r : Nat) (l : j<w.length) :
    finite w a s r (site w j)=a j := by
  have q := fixedWire w s r (site w j)
  rw [wire_eq.mpr ⟨l,rfl⟩] at q
  exact q a

theorem unchanged (w : List Nat) (a s : Tape) (r t : Nat) :
    ∀j<cut w+r+1,steps (seed w a (Reset.setup s)) t j=steps (boardTape w a s r) t j :=
  Machine.Fixed.tickSame (fun j l => (if_pos (by omega)).symm) t

theorem tap (w : List Nat) (a s : Tape) (r t : Nat) {j : Nat} (l : j≤cut w+r) :
    run (finite w a s r) t (↑t-↑j)=steps (seed w a (Reset.setup s)) t j := by
  change Machine.sample (RingScan.row _) _ _=_
  rw [Machine.ordinary]
  exact (unchanged w a s r t _ (by omega)).symm

theorem expose (w : List Nat) (a s : Tape) (r : Nat) :
    Reset.Stored (frame (finite w a s r) (ticks w)) (cut w) (total w a) ∧
    ∀j≤r, drop (western (frame (finite w a s r) (ticks w))) (cut w) j=s j := by
  obtain ⟨h,p⟩ := prepared w a s
  have e := unchanged w a s r (ticks w)
  refine ⟨shows (by unfold cut;omega)
    (Race.Guard.agree (by unfold cut;omega) h (fun j l => e j (by omega))),?_⟩
  intro j l
  rw [finite,west]
  exact (e (cut w+j) (by omega)).symm.trans (congrFun p j)

end Rule30.Selector.Weighted
