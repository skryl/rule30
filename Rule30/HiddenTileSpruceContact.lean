import Rule30.HiddenTileSpruceQueue

/-! Either occupied head admits a single-site diagnostic.
The writer edit also reverses the generated bit and prevents
all positive marked parses on the later launch. -/
namespace Rule30.HiddenTile.Spruce
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open Fast (Clock)
open Birch (Reads At)
open Watched.Control.Motion.Vault.Ray (walk)

variable {x : Row} {n j t r : Nat}

theorem firstPolarity : Flare.Key.polarity reader 0=true := by
  have z := (Flare.Key.head (c:=reader) (n:=2) (j:=0) (w:=[true]) rfl).mpr rfl
  rw [tap1] at z
  rw [←z]
  change frame (Mast.row header) 4 (0+↑(29:Nat))=true
  rw [top.run]
  decide

theorem lastPolarity : Flare.Key.polarity reader 3=true := by
  have z := (Flare.Key.head (c:=reader) (n:=51) (j:=3) (w:=[true]) rfl).mpr rfl
  rw [tap4] at z
  rw [←z]
  change frame (Mast.row header) 102 (0+↑(24:Nat))=true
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

theorem Window.writerSite (h : Window x true) : At reader x 0 0 [] 0 29 :=
  contact h.writer rfl (by rw [tap1];decide) (by rw [firstPolarity,run];exact h.firstBit)

theorem Window.childSite (h : Window x true) : At reader x 49 3 [] 98 122 :=
  contact h.child rfl (by change (122:Int)=reader.tap 4+98;rw [tap4];decide)
    (by rw [lastPolarity];exact h.lastBit)

theorem Window.vetoBit (h : Window x true) : run (Mast.flip x 29) 98 122=false := by
  have q : Strip (Mast.flip x 29) 0 232 (image true ^^^ 2^29) := by
    intro i hi
    rw [Mast.flip,h i hi,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases a : i=29
    · rw [a];simp
    simp [a,show (↑i:Int)≠29 by omega,show 29≠i by omega]
  have e := front (i:=24) (t:=98) q (by decide)
  change run (Mast.flip x 29) 98 122=_ at e
  rw [e]
  decide +kernel

theorem matchZero {y : Row} {k : Nat} {v : Word}
    (e : reader.parse y k (true::v)=true) (l : 2≤k) :
    y 29=reader.row (reader.offset 0 2) 29 := by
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
  exact (f 29 a (by change (29:Int)≤32;decide)).trans
    ((reader.band _ _ _).mp p 29 a (by change (29:Int)≤32;decide))

theorem Window.veto (h : Window x true) :
    ¬reader.Mark 2 1 (frame (Mast.flip x 29) 98) := by
  rintro ⟨k,v,g,e⟩
  have r : Rightmost (Mast.flip x 29) x 29 := by
    refine ⟨by simp [Mast.flip],fun i l => ?_⟩
    rw [Mast.flip,if_neg (by omega)]
  exact (Ruler.front r 98).1 ((matchZero e (by omega)).trans
    (matchZero h.childSite.1.1 (by decide)).symm)

end Rule30.HiddenTile.Spruce
