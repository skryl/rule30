import Rule30.DoubleTapePentRadixTriple

/-! A compact read leaves enough room for three data contacts
and three writes. The last two stages share exact timings. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple
open Hub (first shift)
open Pair (bits digits)
open Seven (rotate)
open Opcode (dest block blockPath)

def beginTape (y : Row) := load front (block y)
def link (y : Row) := load linkCode (block y)
def laneA (o : Op) := Pair.lane (beforeA o.mix) afterA o.u
def laneB (o : Op) := Pair.lane beforeB afterB o.v
def laneC (o : Op) := Pair.lane (beforeC o.gate) (afterC o.gate) o.w
def tapeC (o : Op) (y : Row) := laneC o (Seven.close y)
def tapeB (o : Op) (y : Row) := laneB o (tapeC o y)
def tapeA (o : Op) (y : Row) := laneA o (tapeB o y)
def payload (o : Op) (y : Row) := beginTape (link (link (tapeA o y)))

def input (i : Value) := dest (rotate (rotate i))
def midA (o : Op) (i : Value) := holdA o.mix i (emitA o.mix i o.u)
def midB (o : Op) (i : Value) := holdB i (emitA o.mix i o.u) (emitB i o.v)

theorem step (s : Map) : Path 79 (fun i => dest (s i)) (fun i => dest (rotate (s i))) link :=
  (Path.code linkCode link_cost (fun i => link_act (s i))).join
    (Commands.reindex blockPath (fun i => rotate (s i)))

theorem readPath :
    Path 241 entering input (fun y => beginTape (link (link y))) :=
  (((Path.code front start_cost start_act).join blockPath).join (step id)).join (step rotate)

theorem stage {n : Nat} {src : Labels} {pre post : Code} (d : Bool) (pick give : Map)
    (a : cost pre=n) (b : cost post=61)
    (u : ∀i,apply pre (src i)=entry (pick i))
    (v : ∀i,apply post (entry (Tally.target (pick i) d))=entry (Toggle.routeIn first (give i))) :
    Path (n+104) src (accepted (admitted give first)) (Pair.lane pre post d) := by
  have e : n+104=n+25+(61+18) := by omega
  rw [e]
  exact ((Path.code pre a u).join (Pair.tally pick d)).join (Path.advance post b give first v)

theorem pathA (o : Op) : Path 159 input (accepted (midA o)) (laneA o) := by
  have h := stage (src:=input) o.u (pickA o.mix) (fun i => giveA o.mix i o.u)
    (preA o.mix) postA (inA o.mix) (fun i => outA o.mix i o.u)
  have e : admitted (fun i => giveA o.mix i o.u) first=midA o := by
    funext i
    change shift (giveA o.mix i o.u) (first (giveA o.mix i o.u))=midA o i
    rw [giveA,(digits _ _ _).1,shifted]
    rfl
  rwa [e] at h

theorem pathB (o : Op) : Path 157 (accepted (midA o)) (accepted (midB o)) (laneB o) := by
  let a := fun i => emitA o.mix i o.u
  have h := stage (src:=accepted (midA o)) o.v (fun i => pickB i (a i))
    (fun i => giveB i (a i) o.v) preB postB (fun i => inB o.mix i (a i)) (fun i => outB i _ _)
  have e : admitted (fun i => giveB i (a i) o.v) first=midB o := by
    funext i
    change shift (giveB i (a i) o.v) (first (giveB i (a i) o.v))=midB o i
    rw [giveB,(digits _ _ _).1,shifted]
    rfl
  rwa [e] at h

theorem pathC (o : Op) : Path 157 (accepted (midB o)) (accepted (advance o)) (laneC o) := by
  let a := fun i => emitA o.mix i o.u
  let b := fun i => emitB i o.v
  have h := stage (src:=accepted (midB o)) o.w (fun i => pickC o.gate (a i) (b i))
    (fun i => giveC o.gate (a i) (b i) o.w) (preC _) (postC _)
    (fun i => inC _ i _ _) (fun i => outC _ _ _ _)
  have e : admitted (fun i => giveC o.gate (a i) (b i) o.w) first=advance o := by
    funext i
    change shift (giveC o.gate (a i) (b i) o.w) (first (giveC o.gate (a i) (b i) o.w))=advance o i
    rw [giveC,(digits _ _ _).1,shifted]
    rfl
  rwa [e] at h

theorem checked (o : Op) : Path 792 entering (leaving (advance o)) (payload o) :=
  (((readPath.join (pathA o)).join (pathB o)).join (pathC o)).join (Seven.closePath _)

def control (o : Op) : Control := ⟨payload o,advance o,checked o⟩
def Round (x : Row) (i : Value) (o : Op) (y : Row) := Station.Round x i (control o) y

end Rule30.HiddenTile.Holly.Home.Radix.Triple
