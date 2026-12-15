import Rule30.HiddenTileWillowFlip

/-! Either occupied head admits a single-site diagnostic.
The writer edit also prevents
all positive marked parses on the later launch. -/
namespace Rule30.HiddenTile.Willow
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open Fast (Clock)
open Birch (Reads At)
open Watched.Control.Motion.Vault.Ray (walk)

variable {x : Row} {n j t r : Nat}

theorem firstPolarity : Flare.Key.polarity reader 0=false := by
  have z := (Flare.Key.head (c:=reader) (n:=2) (j:=0) (w:=[true]) rfl).mpr rfl
  rw [tap1] at z
  rw [←z]
  change frame (Mast.row header) 4 (0+↑(32:Nat))=false
  rw [top.run]
  decide

theorem lastPolarity : Flare.Key.polarity reader 3=false := by
  have z := (Flare.Key.head (c:=reader) (n:=51) (j:=3) (w:=[true]) rfl).mpr rfl
  rw [tap4] at z
  rw [←z]
  change frame (Mast.row header) 102 (0+↑(27:Nat))=false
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


variable {i : Slot} {b : Bool} {y : Row}

theorem Ready.pins (g : Ready x i b y) :
    tape x 32=(!b) ∧ run (tape x) 98 125=(!b) := by
  constructor
  · have a := earlyRead (input g.base) (n:=0) (by decide) 32 (by decide)
    rw [Ruler.origin] at a
    rw [show (32:Int)=↑(32:Nat) by decide,a]
    cases b <;> decide
  have a := late x 27
  rw [show (27:Int)-38= -11 by decide,g.mouth.select] at a
  exact a

theorem Ready.writerSite (g : Ready x i true y) : At reader (tape x) 0 0 [] 0 32 :=
  contact g.raw.1 rfl (by rw [tap1];decide) (by rw [firstPolarity,run];exact g.pins.1)

theorem Ready.childSite (g : Ready x i true y) : At reader (tape x) 49 3 [] 98 125 :=
  contact g.raw.2 rfl (by change (125:Int)=reader.tap 4+98;rw [tap4];decide)
    (by rw [lastPolarity];exact g.pins.2)

theorem matchZero {y : Row} {k : Nat} {v : Word}
    (e : reader.parse y k (true::v)=true) (l : 2≤k) :
    y 32=reader.row (reader.offset 0 2) 32 := by
  have f := Birch.prefixDigit (k:=2) e (by omega)
  rw [Clock.check,reader.band] at f
  have a := reader.decrease 1
  rw [tap1] at a
  have p : reader.matchesAt (reader.row (reader.offset (2^k) 2))
      (reader.row (reader.offset 0 2)) 2=true := by
    rw [reader.residue]
    have g := reader.offset_age (2^k) 2
    have b := reader.offset_age 0 2
    have d := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 l)
    omega
  exact (f 32 a (by change (32:Int)≤35;decide)).trans
    ((reader.band _ _ _).mp p 32 a (by change (32:Int)≤35;decide))

theorem Ready.veto (h : Ready x i true y) :
    ¬reader.Mark 2 1 (frame (Mast.flip (tape x) 32) 98) := by
  rintro ⟨k,v,g,e⟩
  have r : Rightmost (Mast.flip (tape x) 32) (tape x) 32 := by
    refine ⟨by simp [Mast.flip],fun i l => ?_⟩
    rw [Mast.flip,if_neg (by omega)]
  exact (Ruler.front r 98).1 ((matchZero e (by omega)).trans
    (matchZero h.childSite.1.1 (by decide)).symm)

end Rule30.HiddenTile.Willow
