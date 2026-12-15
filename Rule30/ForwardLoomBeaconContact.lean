import Rule30.ForwardLoomBeaconQueue

/-! Positive jobs carry two actual heads. For empty jobs the
same second ray is inside the complete empty parse. Reversing
any cell of that parse rules out that parse. -/
namespace Rule30.ForwardLoom.Beacon
open HiddenTile
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open Fast (Clock)
open Birch (Reads At)
open Watched.Control.Motion.Vault.Ray (walk)

variable {x : Row} {s : Job} {n j t r : Nat}

theorem firstPolarity : Flare.Key.polarity reader 0=true := by
  have z := (Flare.Key.head (c:=reader) (n:=2) (j:=0) (w:=[true]) rfl).mpr rfl
  rw [tap1] at z
  rw [←z]
  change frame (Mast.row header) 4 (0+↑(37:Nat))=true
  rw [top.run]
  decide

theorem lastPolarity : Flare.Key.polarity reader 3=true := by
  have z := (Flare.Key.head (c:=reader) (n:=51) (j:=3) (w:=[true]) rfl).mpr rfl
  rw [tap4] at z
  rw [←z]
  change frame (Mast.row header) 102 (0+↑(30:Nat))=true
  rw [top.run]
  decide +kernel

theorem contact (h : Reads reader x n j [true]) (p : t=2*n)
    (q : (r:Int)=reader.tap (j+1)+↑t) (e : run x t r=Flare.Key.polarity reader j) :
    At reader x n j [] t r := by
  refine ⟨h,p,q,e,?_⟩
  have f : (fun i : Int => Mast.altered x t r (i+↑t))=
      Mast.flip (frame x (2*n)) (reader.tap (j+1)) := by
    funext i
    rw [Mast.altered,Mast.flip,Mast.flip,frame,←p,q]
    simp only [Int.add_left_inj]
  rw [f]
  exact Birch.noTrue h.1

theorem Window.writerSite (h : Window x (some true)) : At reader x 0 0 [] 0 37 :=
  contact h.writer rfl (by rw [tap1];decide) (by rw [firstPolarity,run];exact h.firstBit)

theorem Window.childSite (h : Window x (some true)) : At reader x 49 3 [] 98 128 :=
  contact h.child rfl (by change (128:Int)=reader.tap 4+98;rw [tap4];decide)
    (by rw [lastPolarity];exact h.lastBit)

theorem Window.empty (h : Window x s) (l : bit s=false) :
    reader.parse (frame x 6) 3 []=true ∧
    ∀i : Int,22<i → i≤40 → reader.parse (Mast.flip (frame x 6) i) 3 []≠true := by
  have q := h.child
  rw [l] at q
  have z : reader.parse (frame x 6) 3 []=true := q.1
  refine ⟨z,?_⟩
  intro i u v g
  rw [Clock.parse,Clock.check,reader.band] at z g
  have a : reader.tap (Fast.precision 3 [])<i := by rw [show Fast.precision 3 []=6 from rfl,tap6];exact u
  have b : i≤reader.d := v
  have f := (g i a b).trans (z i a b).symm
  simp [Mast.flip] at f

theorem Window.raw (h : Window x s) : run x 1 42=true := by
  have q := h.writer.2
  change [frame (frame x 0) 1 (0+↑(41:Nat))]=[true] at q
  rw [Ruler.origin] at q
  exact (List.cons.inj q).1

end Rule30.ForwardLoom.Beacon
