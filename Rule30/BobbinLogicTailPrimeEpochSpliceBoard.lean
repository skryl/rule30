import Rule30.BobbinLogicTailPrimeEpochSpliceGate
import Rule30.BobbinLogicTailPrimeEpochResumeEdit

/-!
Literal-input launch with blank tails. The assignment controls only
the weighted input pins. All register data, both instructions and
the low-bit comparison occur on the same unedited row. The optional
one-bit experiment uses a separate continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Turn.Splice
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Selector
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (alt)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

variable {a s x : Tape} {m n i j : Nat} {b c d : Bool} {u v : Fin 8} {w : List Nat}

def weights (w : List Nat) := w.map (2*·)
def base (w : List Nat) := Weighted.cut (weights w)+133
def stamp (w : List Nat) (i : Nat) := Weighted.ticks (weights w)+(72+24*i)
def launch (w : List Nat) (a : Tape) (b : Bool) (s : Tape) (m : Nat) :=
  Weighted.boardTape (weights w) a (supply b s) (132+m)
def row (w : List Nat) (a : Tape) (b : Bool) (s : Tape) (m : Nat) :=
  RingScan.row (launch w a b s m)
def registerView (w : List Nat) (a : Tape) (b : Bool) (s : Tape) (m : Nat) (t : Nat) :=
  Resume.view (row w a b s m) (base w) (stamp w (Weighted.total w a)+t)

theorem total (w : List Nat) (a : Tape) :
    Weighted.total (weights w) a=2*Weighted.total w a := by
  induction w generalizing a with
  | nil => rfl
  | cons j w ih =>
    change 2*j*(a 0).toNat+Weighted.total (weights w) (drop a 1)=_
    rw [ih,Weighted.total,Nat.mul_add,Nat.mul_assoc]

theorem outside (w : List Nat) (a : Tape) (b : Bool) (s : Tape) (m : Nat) {z : Int}
    (h : z≤ -↑(base w+m:Nat) ∨ 0<z) : row w a b s m z=false :=
  Weighted.blank (weights w) a (supply b s) (132+m) (by unfold base at h;omega)

theorem input (w : List Nat) (a : Tape) (b : Bool) (s : Tape) (m : Nat) (l : j<w.length) :
    row w a b s m (Weighted.site (weights w) j)=a j :=
  Weighted.input (weights w) a (supply b s) (132+m) (by simpa [weights] using l)

theorem projection (w : List Nat) (b : Bool) (s : Tape) (m : Nat) (z : Int) :
    Wire (Weighted.wire (weights w) z) (fun a => row w a b s m z) :=
  Weighted.fixedWire (weights w) (supply b s) (132+m) z

theorem loaded (w : List Nat) (a : Tape) (b : Bool) (s : Tape) (m : Nat) :
    let x := launch w a b s m
    let k := Weighted.total w a
    (∀j≤k, Same m (drop (steps x (stamp w j)) (base w)) (data b s j)) ∧
    Future (steps x (stamp w k)) (base w) (finish (alt b k)) := by
  obtain ⟨q,d⟩ := Weighted.prepared (weights w) a (supply b s)
  rw [total] at q
  obtain ⟨p,g⟩ := contact (by unfold Weighted.cut;omega) q d
  dsimp only
  constructor
  · intro j l r hr
    rw [drop,launch,←Weighted.unchanged (weights w) a (supply b s) (132+m)
      (stamp w j) (base w+r) (by unfold base;omega),stamp,steps_add]
    exact congrFun (p j l) r
  apply Race.Guard.agree (by omega) g
  intro r hr
  rw [launch,←Weighted.unchanged (weights w) a (supply b s) (132+m)
    (stamp w (Weighted.total w a)) r (by omega),stamp,
    steps_add _ (Weighted.ticks (weights w)) (72+24*Weighted.total w a)]

theorem visits (w : List Nat) (a : Tape) (b : Bool) (s : Tape) (m : Nat)
    (l : j≤Weighted.total w a) :
    Same m (Resume.view (row w a b s m) (base w) (stamp w j)) (data b s j) := by
  rw [row,Resume.raw]
  exact (loaded w a b s m).1 j l

theorem generated (w : List Nat) (a : Tape) (b : Bool) (l : 4≤m) (h : Same 4 s (Resume.code c u)) :
    let k := Weighted.total w a
    Output (alt b k) c (quotient b c u k) (registerView w a b s m) := by
  obtain ⟨v,g⟩ := loaded w a b s m
  have z := acts b h (Weighted.total w a)
  have e := dispatch g (fun r hr => (v _ (Nat.le_refl _) r (by omega)).trans (z r hr))
  simp only [Output,registerView,row,Resume.raw,steps_add _ (stamp w (Weighted.total w a))] at *
  exact e

theorem trajectory (w : List Nat) (a : Tape) (b : Bool) (s : Tape) (m : Nat) :
    Same m (registerView w a b s m 48) (result b s (Weighted.total w a)) := by
  obtain ⟨v,g⟩ := loaded w a b s m
  obtain ⟨p,q⟩ := pass g
  obtain ⟨_,y,_⟩ := execute q
  rw [registerView,row,Resume.raw,steps_add,show 48=24+24 by rfl,steps_add _ 24 24,y,p,result]
  exact fillLocalMany (fillLocalMany (v _ (Nat.le_refl _)) _) _

/-- The diagnostic changes the generated first cell before the second
instruction. The tag changes, the quotient and boundary history agree. -/
theorem diagnostic (hn : 2≤n) (q : Future x n (post b)) (h : Same 4 (drop x n) (Resume.code d v)) :
    Future (Resume.flip x n) n (post b) ∧ Same 4 (drop (Resume.flip x n) n) (Resume.code (!d) v) := by
  have t : ∀ (d : Bool) (v : Fin 8) (j : Fin 4),
      Resume.code (!d) v j.val=(Resume.code d v j.val ^^ decide (j.val=0)) := by decide +kernel
  refine ⟨Race.Guard.agree hn q (by intro r hr;simp [Resume.flip,Nat.ne_of_lt hr]),?_⟩
  intro r l
  have z := t d v ⟨r,l⟩
  dsimp only at z
  rw [z,←h r l,drop,drop,Resume.flip]
  simp only [show n+r=n ↔ r=0 by omega]

end Field.Pair.Prime.Epoch.Half.Memory.Turn.Splice
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
