import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkGate

/-!
Translate the physical fork and its eastern controller together.
The latter remains valid under an arbitrary replacement strictly
west of site a, allowing a stationary receiver to be installed.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
open Ruler (frame)
set_option maxRecDepth 5600
set_option maxHeartbeats 2900000

def init (B G H D L : Bool) : Data := ⟨H,D,L,G,B,2⟩
def center (x : Row) (a : Int) : Row := fun i=>x (a-2+i)
def shift (a : Int) (B G H D L : Bool) : Row :=
  fun i=>board (fun _=>false) (init B G H D L) (i-a+2)
def sample (x : Row) (a : Int) (j : Nat) := center (frame x (duration j)) a
def observed (x : Row) (a : Int) (j : Nat) := read (sample x a j)

variable (a : Int) (B G H D L : Bool)

theorem seed : Center.Edge (shift a B G H D L) a := by
  refine ⟨?_,fun i l=>if_pos (by omega : i-a+2<2)⟩
  rw [shift,show a-a+2=2 by omega]
  exact ((installed _ _).pins.1).trans (by decide +kernel :
    (↑(2:Fin 4):Nat).testBit 1=true)

theorem bits : BlockCut.Has (shift a B G H D L) a 0 (literals B G H D L) 9 := by
  have q := (installed (fun _=>false) (init B G H D L)).state.2
  have r : ∀b g h d l,∀i:Fin 9,(init b g h d l).box.seed.testBit i.val=
      (literals b g h d l).testBit i.val := by decide +kernel
  intro i u
  simp only [BlockCut.along,Int.natCast_zero,Int.sub_zero,Rule30.run,shift]
  rw [show a+↑i-a+2=2+↑i by omega,←q i (by omega)]
  exact r _ _ _ _ _ ⟨i,u⟩

theorem load : Front (Rule30.run (shift a B G H D L) 8) (a-8) (gate B G H D L) :=
  generated _ _ _ _ _ (seed a B G H D L) (bits a B G H D L)

theorem tails :
    (∀i,i<a → shift a B G H D L i=false) ∧
    ∀i,a+199≤i → shift a B G H D L i=fixed (i-a+2) := by
  exact ⟨(seed _ _ _ _ _ _).2,fun _ l=>(Duet.tails _ _).2 _ (by omega)⟩

theorem free_inputs (b g h d l : Bool) (i : Int) (u : i<a+2 ∨ a+6<i) :
    shift a B G H D L i=shift a b g h d l i := by
  rw [shift,shift]
  by_cases e : i<a ∨ a+6<i
  · exact free _ _ _ _ (by omega)
  have h1 := (installed (fun _=>false) (init B G H D L)).pins
  have h2 := (installed (fun _=>false) (init b g h d l)).pins
  rcases (by omega : i-a+2=2 ∨ i-a+2=3) with z|z
  · rw [z];exact h1.1.trans h2.1.symm
  rw [z];exact h1.2.1.trans h2.2.1.symm

theorem alignment (x : Row) (t : Nat) : frame (center x a) t=center (frame x t) a := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin]
  | succ t ih =>
    funext i
    rw [HiddenTile.advance,ih]
    unfold center
    rw [HiddenTile.advance,show a-2+(i+1)=a-2+i+1 by omega,show a-2+(i+2)=a-2+i+2 by omega]

variable {a : Int} {x : Row}

theorem fitted (h : ∀i,a≤i → x i=shift a B G H D L i) :
    Fits (center x a) (init B G H D L) := by
  intro i l
  rw [center,h _ (by omega),shift,show a-2+i-a+2=i by omega]

theorem controller (h : ∀i,a≤i → x i=shift a B G H D L i) (j : Nat) :
    Fits (sample x a j) (exec (init B G H D L) j) := by
  rw [sample,←alignment]
  exact (fitted _ _ _ _ _ h).after _

theorem readout (h : ∀i,a≤i → x i=shift a B G H D L i) (j : Nat) :
    observed x a j=exec (init B G H D L) j :=
  (controller _ _ _ _ _ h j).literal.1

theorem joint (a : Int) (k j : Nat) :
    let x := shift a B G H D L
    Output (Rule30.run x (date k)) (a-6-2*↑k) (rotate (gate B G H D L) k) ∧
      observed x a j=exec (init B G H D L) j :=
  ⟨(circuit _ _ _ _ _ (seed a B G H D L) (bits a B G H D L)).2 k,
   readout _ _ _ _ _ (fun _ _=>rfl) j⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
