import Rule30.TrackQuorumPursuitRecord

/-! Searches over column choices, without enumerating paths. All
three requested signs must be found on the same physical trial. -/
namespace Rule30.TrackQuorum.Pursuit.Record
open Header (reference)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def choices (r : Nat) :=
  (List.range (2*r+1)).flatMap (fun i => [signed (16-r+i) true,signed (16-r+i) false])

def pairs (r m : Nat) :=
  let z := choices r
  z.all (fun a => z.all (fun b =>
    decide ((mask m &&& a &&& (b >>> 1)) ≠ 0)))

def triples (r m : Nat) :=
  let z := choices r
  z.all (fun a => z.all (fun b => z.all (fun c =>
    decide ((mask m &&& a &&& (b >>> 1) &&& (c >>> 2)) ≠ 0))))

theorem checked : (List.range 16).all (fun i => triples 2 (i+1))=true := by decide +kernel

end Rule30.TrackQuorum.Pursuit.Record
