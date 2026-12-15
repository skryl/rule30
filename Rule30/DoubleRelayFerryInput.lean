import Rule30.DoubleRelayFerryBoard

/-!
Only the two unary heights determine the tape, its length, and the
one outlying timing marker. The distance to the marker also records
the sum of the two inputs, needed to read the accumulated transfer.
-/
namespace Rule30.Two.Ferry
open Feedback (args input args_input)
open Feedback.Wall Recurrent Recurrent.Line
open Choice (board distance)
open Choice.Index (put tag)

def letters (x y : Nat) := words (max x y) (.pair x y)
def short (x y : Nat) := 176*(x+y)+12-80*max x y
def long (x y : Nat) := 163360*(x+y)+20-80*max x y
def padding (x y : Nat) :=
  if Feedback.Pad.check (short x y) (letters x y) then short x y else long x y

def extent (x y : Nat) := distance (max x y) (padding x y)
def total (m : Nat) := if m%16=12 then m/176 else m/163360

theorem total_eq (x y : Nat) : total (extent x y)=x+y := by
  unfold total extent distance padding short long
  split <;> split <;> omega

theorem room (x y : Nat) : 1040*max x y+8+64≤6*extent x y := by
  unfold extent distance padding short long
  split <;> omega

theorem clears (x y : Nat) : Feedback.Pad.Clear (letters x y) (padding x y) := by
  have p : (letters x y).length=2*max x y := size _ _
  unfold padding
  split
  · exact ⟨by unfold short;omega,by unfold short;omega,Or.inr (by assumption)⟩
  exact ⟨by unfold long;omega,by unfold long;omega,
    Or.inl (by unfold Feedback.Pad.Wide long;omega)⟩

theorem phase (x y : Nat) : padding x y%8=4 := by
  unfold padding short long
  split <;> omega

def raw (x y : Nat) (g : Bool) :=
  Feedback.seed (line (max x y) (.pair x y) (padding x y)) (!g)

def seed (x y : Nat) (g : Bool) := put (raw x y g) (extent x y)
def install (x y : Nat) (g : Bool) := board (seed x y g) (max x y) (padding x y)

theorem compiled (x y : Nat) (g : Bool) :
    Ready (seed x y g) (max x y) (.pair x y) g (padding x y) := by
  have p := Feedback.start (line (max x y) (.pair x y) (padding x y)) (!g)
  rw [Feedback.packet,Bool.not_not] at p
  refine ⟨rfl,⟨?_,?_⟩,clears _ _,phase _ _⟩
  · intro i hi
    rw [seed,put,if_neg (by omega)]
    exact p.base _ hi
  intro i hi
  rw [seed,put,if_neg (by omega)]
  exact p.data _ hi

theorem independent (x y : Nat) (i : Int) (h : i<6*↑(extent x y) ∨ 6*↑(extent x y)+102≤i) :
    install x y true i=install x y false i := by
  unfold install board place seed put raw Feedback.seed
  unfold extent at h
  split
  · rfl
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega)]

def row (w : List Bool) := let (x,y,g) := args w; install x y g
def width (w : List Bool) := extent (args w).1 (args w).2.1
def encoding := Feedback.patch Feedback.Parity.period (fun w => -66*↑(width w))
  (fun w => 84*width w+139) row

theorem encoding_row (w : List Bool) : encoding.row w=row w := by
  apply Feedback.patched
  · intro i hi
    let k := width w
    let j := (-66*(k:Int)-i-1).toNat
    have e : Feedback.Parity.period.read j=decide (j%2=0) := by
      have p : ∀ n : Fin Feedback.Parity.period.bits.length,
          Feedback.Parity.period.bits.get n=decide (n.val=0) := by decide
      exact p ⟨_,Nat.mod_lt j Feedback.Parity.period.positive⟩
    let x := (args w).1
    let y := (args w).2.1
    let g := (args w).2.2
    change i< -66*k at hi
    change Feedback.Parity.period.read j=put (raw x y g) k (i-6*k)
    have p : Feedback.Pad.Fixed (line (max x y) (.pair x y) (padding x y)) k := by
      have f := Feedback.Pad.finite (words (max x y) (.pair x y)) (padding x y)
      rw [size,show Feedback.Pad.width (2*max x y) (padding x y)=extent x y by
        unfold Feedback.Pad.width extent distance;omega] at f
      exact f
    rw [e,put,if_neg (by omega),raw,Feedback.seed,if_pos (by omega),p _ (by omega),stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    change put (Feedback.seed _ _) (width w) (i-6*↑(width w))=false
    rw [put,if_neg (by omega),Feedback.seed,if_neg (by omega),if_neg (by omega)]

theorem launch (x y : Nat) (g : Bool) : encoding.row (input x y g)=install x y g := by
  rw [encoding_row,row,args_input]

theorem pulse (x y : Nat) (g : Bool) (t : Nat) :
    detector.fires (run (encoding.row (input x y g)) t) ↔
      t=13*extent x y+4 ∧ (x<y ∨ x=y ∧ g=decide (x%2=1)) := by
  rw [launch]
  exact (compiled x y g).alarm _

end Rule30.Two.Ferry
