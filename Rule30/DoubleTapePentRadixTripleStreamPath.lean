import Rule30.DoubleTapePentRadixTripleStream

/-! The productive block fits the 792-command deadline. Empty
and live visits use exactly the same preinstalled program. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Hub (first shift)
open Pair (bits digits)

def tail3 (g : Gate) := Pair.lane pre3 (post3 g) false
def tail2 (g : Gate) (v : Bool) (y : Row) := Pair.lane pre2 post2 v (tail3 g (Seven.close y))
def tail1 (g : Gate) (d : Data) (y : Row) := Pair.lane pre1 post1 d.1 (tail2 g d.2 y)
def body (g : Gate) (d : Data) (y : Row) := beginTape (link (link (tail1 g d y)))
def old (u : Bool) (i : Value) := hold1 (first i) u
def both (d : Data) (i : Value) := hold2 (first i) d.1 d.2

theorem firstPath (u : Bool) : Path 159 input (accepted (old u)) (Pair.lane pre1 post1 u) := by
  have h := stage (src:=input) u (fun i => pinA (first i)) (fun i => emit1 (first i) u)
    sizes.1 sizes.2.2.2.1 enter1 (fun i => exit1 _ _)
  have e : admitted (fun i => emit1 (first i) u) first=old u := by
    funext i
    change shift (emit1 (first i) u) (first (emit1 (first i) u))=old u i
    rw [emit1,(digits _ _ _).1,shifted]
    rfl
  rwa [e] at h

theorem secondPath (d : Data) :
    Path 157 (accepted (old d.1)) (accepted (both d)) (Pair.lane pre2 post2 d.2) := by
  have h := stage (src:=accepted (old d.1)) d.2 (fun i => pinB (first i) d.1)
    (fun i => emit2 (first i) d.1 d.2) sizes.2.1 sizes.2.2.2.2
    (fun i => enter2 _ _) (fun i => exit2 _ _ _)
  have e : admitted (fun i => emit2 (first i) d.1 d.2) first=both d := by
    funext i
    change shift (emit2 (first i) d.1 d.2) (first (emit2 (first i) d.1 d.2))=both d i
    rw [emit2,(digits _ _ _).1,shifted]
    rfl
  rwa [e] at h

theorem thirdPath (g : Gate) (d : Data) :
    Path 157 (accepted (both d)) (accepted (write g d)) (tail3 g) := by
  have h := stage (src:=accepted (both d)) false (fun i => pinC (first i) d.1 d.2)
    (fun i => emit3 g (first i) d.1 d.2) sizes.2.2.1 (last_size g)
    (fun i => enter3 _ _ _) (fun i => exit3 _ _ _ _)
  have e : admitted (fun i => emit3 g (first i) d.1 d.2) first=write g d := by
    funext i
    change shift (emit3 g (first i) d.1 d.2) (first (emit3 g (first i) d.1 d.2))=write g d i
    rw [emit3,(digits _ _ _).1,shifted]
    rfl
  rw [e] at h
  exact h

theorem path (g : Gate) (d : Data) : Path 792 entering (leaving (write g d)) (body g d) :=
  (((readPath.join (firstPath d.1)).join (secondPath d)).join (thirdPath g d)).join (Seven.closePath _)

def block (g : Gate) (d : Data) : Control := ⟨body g d,write g d,path g d⟩
def Visit (x : Row) (i : Value) (g : Gate) (d : Data) (y : Row) :=
  Station.Round x i (block g d) y

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
