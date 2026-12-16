import Rule30.TrackFrontRimBound

namespace Rule30.TrackFront.Rim
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
open Coupler.Wicket.Compact (two)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 600000

variable {x : Row} {a : Int} {k n t v w z : Nat}

open Coupler.Wicket (Ready ready rearm)
open Coupler.Wicket.Cell (slide slideWord)
open Coupler.Wicket.Compact (Same)

def Returns (x : Row) (a : Int) (n : Nat) :=
  Ready x a ∧ Ready (run x 11) a ∧ Ready (run x 22) a ∧
  Same a n x (run x 22)

def CheckReturn (v n : Nat) :=
  v%16=10 ∧ slide v 11%16=10 ∧ slide v 22%2^n=v%2^n

instance (v n : Nat) : Decidable (CheckReturn v n) := by
  unfold CheckReturn
  infer_instance

theorem closes (c : CheckReturn v n) (l : 4≤n) (b : Base x a 2)
    (e : word x a (22+n)=v%2^(22+n)) : Returns x a n := by
  have h := ready b ((initial e (k:=4) (by omega)).trans c.1)
  have u : x (a+3)=true := by
    have f := word_bit x a (show 3<4 by decide)
    rw [initial e (by omega),c.1] at f
    exact f.symm.trans (by decide)
  have f := rearm h u
  have m : run x 11 (a+3)=true := by
    have g := word_bit (run x 11) a (show 3<4 by decide)
    rw [slideWord (t:=11) b (by decide) (initial e (by omega)),c.2.1] at g
    exact g.symm.trans (by decide)
  have g := rearm f m
  rw [← run_add] at g
  refine ⟨h,f,g,?_⟩
  intro i d
  by_cases s : i<a
  · rw [b i s,g.1.1 i s]
  have p := (slideWord b (by decide : 22≤22) e).trans c.2.2
  have q := congrArg (fun w : Nat => w.testBit (i-a).toNat)
    ((initial e (k:=n) (by omega)).trans p.symm)
  dsimp only at q
  rw [word_bit _ _ (by omega),word_bit _ _ (by omega),
    show a+↑(i-a).toNat=i by omega] at q
  exact q

def modified : Nat := 0x61c84bfe6e9b4b03080049a8f0c0af288fab3a5382c4d9d70b7f88a

theorem longer (b : Base x a 2) (e : word x a 219=modified%2^219) :
    Returns x a 197 := closes (v:=modified) (by decide +kernel) (by decide) b e

end Rule30.TrackFront.Rim
