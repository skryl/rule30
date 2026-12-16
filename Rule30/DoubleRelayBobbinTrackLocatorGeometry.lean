import Rule30.DoubleRelayBobbinTrackOriginChecksum
import Rule30.Clock

/-! Relative age from two adjacent stationary columns on arbitrary moving-frame shots of a single rooted seed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

/-- A finite master block is already enough. The rest of the argument
does not use its eastern width, shape or any command fields. -/
def shot (x : Row) (a : Nat) := Ruler.frame x a

/-- One pair of laboratory sites, with the second bit masked whenever
the first site is high. No information before the sampling start. -/
def log (x : Row) (a s : Nat) := record (run (shot x a) s)

def extent (a s : Nat) := 2*a+s

variable {x : Row} {a b s t B : Nat}

theorem west (r : Clock.Root x) (a s : Nat) :
    Edge (run (shot x a) s) (-↑(extent a s)) := by
  have h : Edge (shot x a) (0-2*↑a) := by
    have e : Edge x 0 := ⟨r.high,r.blank⟩
    have g := e.after a
    constructor
    · rw [shot,Ruler.frame,show 0-2*↑a+(↑a:Int)=0-↑a by omega]
      exact g.1
    intro i l
    exact g.2 _ (by omega)
  rw [show -(↑(extent a s):Int)=0-2*↑a-↑s by unfold extent;omega]
  exact h.after s

theorem width (r : Clock.Root x) (u : extent a s≤B) :
    Origin.measure (log x a s) B=extent a s :=
  Origin.measured (west r a s) u

theorem sample (x : Row) (a s k j : Nat) :
    back (log x a s) k j=Carrier.ray x (a+s+j) (↑(extent a s)+↑j-↑k) := by
  rw [log,Origin.raw_back,←run_add,shot]
  rw [show run (Ruler.frame x a) (s+j) (-↑k) =
    Ruler.frame (Ruler.frame x a) (s+j) (-↑k-↑(s+j:Nat)) by rw [Ruler.frame,Int.sub_add_cancel]]
  rw [←Ruler.add,Carrier.ray,Ruler.frame,←Nat.add_assoc]
  congr 1
  unfold extent
  omega

def Paired (f g : Stream) (B : Nat) := ∀i≤B,f i=g i

theorem range (r : Clock.Root x) (e : Paired (log x a s) (log x b t) B)
    (y : extent a s=extent b t) {j : Nat} (l : extent a s+2*j≤B) :
    Carrier.Agree (↑(extent a s)+↑j)
      (Carrier.ray x (a+s+j)) (Carrier.ray x (b+t+j)) := by
  intro i h
  by_cases k : i<0
  · rw [(r.after _).blank _ k,(r.after _).blank _ k]
  let m := (↑(extent a s)+↑j-i : Int).toNat
  have z := Origin.back_window e m j (by dsimp only [m];omega)
  rw [sample,sample,←y,show (↑(extent a s)+↑j-↑m:Int)=i by dsimp only [m];omega] at z
  exact z

end Rule30.DoubleRelay.Bobbin.Track.Locator
