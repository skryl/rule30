import Rule30.DoubleTapePentRadixPair

/-! One path for all pairs of data. Only the two one-bit tally
fields depend on the data. All remaining instructions are constant. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair
open Hub (first)
open Recurrent (frame)
open Seven (rotate)
open Opcode (dest)
open Commands (link)

def lane (before after : Code) (d : Bool) (y : Row) :=
  load before (Tally.gate d (Seven.stage after y))
def secondTape (v : Bool) (y : Row) := lane beforeB afterB v (Seven.close y)
def firstTape (d : Data) (y : Row) := lane beforeA afterA d.1 (secondTape d.2 y)
def payload (d : Data) (y : Row) := Opcode.beginTape (link (link (firstTape d y)))

theorem tally (s : Map) (d : Bool) :
    Path 25 (leaving s) (leaving (fun i => Tally.target (s i) d)) (Tally.gate d) := by
  constructor
  · intro x y j l h
    apply batchSame _ Tally.safeFirst l
    intro k a b
    change j+19*↑(18:Nat)≤k at a
    apply batchSame _ (Tally.safeSecond d) b
    intro r u w
    change k+19*↑(7:Nat)≤r at u
    exact h r (by omega) w
  · intro x y i h
    have q := (Tally.emit (i:=s i) (y:=y) h).read
    rwa [←Recurrent.frame_add] at q
  intro x y z i r j t g h l e
  exact sameWest g.base h.base (by omega)

theorem lanePath {src : Labels} {pre post : Code} (d : Bool) (pick give : Map)
    (a : cost pre=80) (b : cost post=81)
    (u : ∀i,apply pre (src i)=entry (pick i))
    (v : ∀i,apply post (entry (Tally.target (pick i) d))=entry (Toggle.routeIn first (give i))) :
    Path 204 src (accepted (admitted give first)) (lane pre post d) :=
  ((Path.code pre a u).join (tally pick d)).join (Path.advance post b give first v)

def scanned (i : Value) := dest (rotate (rotate i))
def interim (u : Bool) (i : Value) := hold i (left i u)

theorem pathA (u : Bool) : Path 204 scanned (accepted (interim u)) (lane beforeA afterA u) := by
  have h := lanePath (src:=scanned) u pickA (fun i => giveA i u) lengths.1 lengths.2.1
    inA (fun i => outA i u)
  have e : admitted (fun i => giveA i u) first=interim u := by
    funext i
    change Hub.shift (giveA i u) (first (giveA i u))=hold i (left i u)
    rw [firstTaken,giveA,(digits _ _ _).1]
  rwa [e] at h

theorem pathB (d : Data) :
    Path 204 (accepted (interim d.1)) (accepted (advance d)) (lane beforeB afterB d.2) := by
  have h := lanePath (src:=accepted (interim d.1)) d.2
    (fun i => pickB i (left i d.1)) (fun i => giveB i (left i d.1) d.2)
    lengths.2.2.1 lengths.2.2.2 (fun i => inB i _) (fun i => outB i _ _)
  have e : admitted (fun i => giveB i (left i d.1) d.2) first=advance d := by
    funext i
    change Hub.shift (giveB i (left i d.1) d.2) (first (giveB i (left i d.1) d.2))=advance d i
    rw [secondTaken,giveB,(digits _ _ _).1,advance]
  rwa [e] at h

theorem checked (d : Data) : Path 792 entering (leaving (advance d)) (payload d) :=
  ((((Opcode.firstPath.join (Commands.step id)).join (Commands.step rotate)).join
    (pathA d.1)).join (pathB d)).join (Seven.closePath _)

def control (d : Data) : Control := ⟨payload d,advance d,checked d⟩
def Round (x : Row) (i : Value) (d : Data) (y : Row) := Station.Round x i (control d) y

end Rule30.HiddenTile.Holly.Home.Radix.Pair
