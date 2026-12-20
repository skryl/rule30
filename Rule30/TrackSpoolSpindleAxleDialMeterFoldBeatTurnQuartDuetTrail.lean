import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetPins
import Rule30.BlockPalette

/-!
Two literal sign choices launch the same recurrent controller and a
moving western edge. Its first 37 cells suffice to locate a freshly
written control bit at every moving address at or west of the controller.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Trail
open Ruler (frame)
open BlockCut (leftIter)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def input (b : Bool) : Data := ⟨false,true,true,true,b,2⟩
def row (b : Bool) : Row := board (fun _=>false) (input b)
def word (b : Bool) := if b then 0x7d23c58ed else 0x7d23c58e9
def phase (b : Bool) (n : Nat) := leftIter (word b) n % 2^37

theorem live (b : Bool) : (input b).carry=true ∧ (input b).enabled=true := by
  exact ⟨rfl,rfl⟩

theorem start (b : Bool) : Fits (row b) (input b) := installed _ _

theorem edge (b : Bool) : Center.Edge (row b) 2 := by
  refine ⟨(start b).pins.1.trans (by cases b <;> decide +kernel),?_⟩
  intro i l;exact (tails _ _).1 _ l

theorem launch (b : Bool) : BlockCut.Has (row b) 2 0 (word b) 37 := by
  have e := (start b).state.2
  have d : (input b).box.seed%2^37=word b := by cases b <;> decide +kernel
  intro i l
  simp only [BlockCut.along,Int.natCast_zero,Int.sub_zero,Rule30.run]
  rw [←e i (by omega),←d,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem loop : ∀b,phase b 60=phase b 52 := by decide +kernel

theorem following : ∀b,∀k:Fin 60,BlockCut.westStep (phase b k.val)%2^37=phase b (k.val+1) :=
  by decide +kernel

theorem mask {x : Row} {t v : Nat} (h : BlockCut.Has x 2 t v 37) :
    BlockCut.Has x 2 t (v%2^37) 37 := by
  intro i l
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,h i l]

theorem finite (b : Bool) (n : Nat) :
    ∃k:Fin 60,BlockCut.Has (row b) 2 n (phase b k.val) 37 := by
  induction n with
  | zero => exact ⟨0,mask (launch b)⟩
  | succ n ih =>
    obtain ⟨k,l⟩ := ih
    have a := mask (l.step (edge b))
    rw [following] at a
    by_cases e : k.val+1<60
    · exact ⟨⟨_,e⟩,a⟩
    rw [show k.val+1=60 by omega,loop] at a
    exact ⟨52,a⟩

/-- The designated bit flips at age one. The next ray west uses
this newly written value without a delay or a decoder. -/
def Issued (x : Row) (r : Int) (v : Bool) :=
  x r=(!v) ∧ x (r+1)=true ∧ (x (r+2) || x (r+3))=true
def Used (x : Row) (r : Int) (v : Bool) :=
  x r=(!v) ∧ frame x 1 r=v ∧ frame x 1 (r+1)=false ∧
    frame x 2 (r-1)=(frame x 1 (r-1) ^^ v) ∧
    frame x 2 (r-1)≠(frame x 1 (r-1) ^^ x r)

theorem consume {x : Row} {r : Int} {v : Bool} (h : Issued x r v) : Used x r v := by
  obtain ⟨a,b,c⟩ := h
  have d : frame x 1 r=v := by
    rw [HiddenTile.advance,Ruler.origin,a,b,localRule]
    simp
  have e : frame x 1 (r+1)=false := by
    rw [HiddenTile.advance,Ruler.origin,b,localRule,show r+1+1=r+2 by omega,
      show r+1+2=r+3 by omega,c]
    rfl
  have g : frame x 2 (r-1)=(frame x 1 (r-1) ^^ v) := by
    rw [HiddenTile.advance,show r-1+1=r by omega,show r-1+2=r+1 by omega,d,e,
      localRule,Bool.or_false]
  refine ⟨a,d,e,g,?_⟩
  rw [g,a]
  exact (by decide : ∀x y:Bool,(x ^^ y)≠(x ^^ !y)) _ _

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Trail
