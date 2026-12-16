import Rule30.DoubleTapePentRadixShift

/-! The whole productive turn. Both old control bits select the
placement while the only varying fields in the command are u and v. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Hub (first second shift)
open Pair (digits)

def tail3 := Pair.lane pre3 post3 false
def lane (v : Bool) (y : Row) := load pre2 (Cell.gate v (Seven.stage post2 y))
def tail2 (v : Bool) (y : Row) := lane v (tail3 (Seven.close y))
def tail1 (d : Data) (y : Row) := Pair.lane pre1 post1 d.1 (tail2 d.2 y)
def body (d : Data) (y : Row) := beginTape (link (link (tail1 d y)))
def old (u : Bool) (i : Value) := hold1 (first i) (second i) u
def both (d : Data) (i : Value) := hold2 (first i) (second i) d.1 d.2

theorem pathA (u : Bool) : Path 159 input (accepted (old u)) (Pair.lane pre1 post1 u) := by
  have h := stage (src:=input) u (fun i => pinA (first i) (second i))
    (fun i => emit1 (first i) (second i) u) sizes.1 sizes.2.2.2.1 enter1 (fun i => exit1 _ _ _)
  have e : admitted (fun i => emit1 (first i) (second i) u) first=old u := by
    funext i
    change shift (emit1 (first i) (second i) u) (first (emit1 (first i) (second i) u))=old u i
    rw [emit1,(digits _ _ _).1,shifted]
    rfl
  rwa [e] at h

theorem pathB (d : Data) :
    Path 157 (accepted (old d.1)) (accepted (both d)) (lane d.2) := by
  let pick := fun i => pinB (first i) (second i) d.1
  let give := fun i => emit2 (first i) (second i) d.1 d.2
  have h : Path 157 (accepted (old d.1)) (accepted (admitted give first)) (lane d.2) :=
    ((Path.code pre2 sizes.2.1 (fun i => enter2 (first i) (second i) d.1)).join
      (Cell.path pick d.2)).join (Path.advance post2 sizes.2.2.2.2.1 give first
        (fun i => exit2 _ _ _ _))
  have e : admitted give first=both d := by
    funext i
    change shift (give i) (first (give i))=both d i
    rw [show give i=emit2 (first i) (second i) d.1 d.2 from rfl,emit2,(digits _ _ _).1,shifted]
    rfl
  rwa [e] at h

theorem pathC (d : Data) :
    Path 157 (accepted (both d)) (accepted (write d)) tail3 := by
  let give := fun i => emit3 (first i) (second i) d.1 d.2
  have h := stage (src:=accepted (both d)) false (fun i => pick (first i) (second i) d.1 d.2)
    give sizes.2.2.1 sizes.2.2.2.2.2 (fun i => enter3 _ _ _ _) (fun i => exit3 _ _ _ _)
  have e : admitted give first=write d := by
    funext i
    change shift (give i) (first (give i))=write d i
    rw [show give i=emit3 (first i) (second i) d.1 d.2 from rfl,emit3,(digits _ _ _).1,shifted]
    rfl
  rwa [e] at h

theorem path (d : Data) : Path 792 entering (leaving (write d)) (body d) :=
  (((readPath.join (pathA d.1)).join (pathB d)).join (pathC d)).join (Seven.closePath _)

def block (d : Data) : Control := ⟨body d,write d,path d⟩
def Visit (x : Row) (i : Value) (d : Data) (y : Row) := Station.Round x i (block d) y

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
