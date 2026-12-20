import Rule30.TrackBeaconLaunchAlarm

/-!
The first three configurations are read at 0, 7 and 37. Each bit of a
record has its own site. Occupancy uses its leading one-hot data bit.
The assignment of sites is the same on all four seeds and the diagnostic.
-/
namespace Rule30.TrackBeaconLaunch
open TrackBeaconGrowth (Trial select active)
open DoubleRelay.Bobbin
open TrackSpool (block many)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 4500000

def loadPins : List Int := [-22,-15,-8,-1,5,9,10,11,12,13,14,15]
def load (x : Row) : State := ⟨Weave.slot (x 16),loadPins.map x⟩

theorem loaded (a b : Bool) : load (seed a b)=source a b := by
  cases a <;> cases b <;> rfl

def yPins : List Int := (List.range 48).map fun i =>
  match i with
  | 2 => 6
  | 14 => 8
  | 23 => 14
  | 30 => 15
  | 39 => 16
  | _ => 21+↑i

def xPins : List Int := (List.range 32).map fun i =>
  match i with
  | 0 => 13
  | 9 => 17
  | 16 => 22
  | 25 => 35
  | _ => 51+↑i

theorem disjoint : (16::loadPins).Nodup ∧ (3::yPins).Nodup ∧ (26::xPins).Nodup := by
  decide +kernel

def intermediate (x : Row) : State :=
  ⟨Weave.slot (x 3),(if x 6 then (yPins.take 12).map x else []) ++
    (if x 8 then (yPins.drop 12).map x else [])⟩

def next (x : Row) : State := ⟨Weave.slot (x 26),if x 13 then xPins.map x else []⟩

theorem installed (c : Trial) : intermediate (board c)=entry (left c) (right c) := by
  have words : ∀ d : Trial,
      ((yPins.take 12).map (board d))=(field false).map (fun v => v && left d) ∧
      ((yPins.drop 12).map (board d))=(field true).map (fun v => v && right d) := by
    decide +kernel
  obtain ⟨p,q,r,_⟩ := entry_bits c
  rw [intermediate,p,q,r,(words c).1,(words c).2,entry]
  cases left c <;> cases right c <;> simp

def test (c : Trial) (i : Int) := if 50<i then false else trace c 30 i

theorem test_eq (c : Trial) (i : Int) (h : 0≤i) : test c i=run (board c) 30 i := by
  rw [test]
  split
  · have a := Cascade.ahead (board c) 20 (ahead c) 30 (20+30-i) (by omega)
    rw [Cascade.frame,show 20+↑(30:Nat)-(20+30-i)=i by omega] at a
    exact a.symm
  exact trace_eq _ _ _ (by omega) (by omega)

theorem output (c : Trial) :
    let x := run (board c) 30
    x 26=phase c ∧ x 13=active c ∧
      xPins.map x=(many (block false) 2).map (fun v => v && active c) := by
  have t : ∀ d : Trial, test d 26=phase d ∧ test d 13=active d ∧
      xPins.map (test d)=(many (block false) 2).map (fun v => v && active d) := by
    decide +kernel
  have s := t c
  have n : ∀ j∈xPins, 0≤j := by decide +kernel
  rw [test_eq _ _ (by decide),test_eq _ _ (by decide),
    List.map_congr_left (g:=run (board c) 30) (fun i h => test_eq c i (n _ h))] at s
  exact s

theorem crossed (c : Trial) : next (run (board c) 30)=result (left c) (right c) 0 false := by
  have q := output c
  have p : active c=(left c && right c) := by clear q;revert c;decide
  rw [next,q.1,q.2.1,q.2.2,result,phase,p]
  cases left c <;> cases right c <;> simp

theorem consecutive (c : Trial) :
    next (run (board c) 30)=Code.pass (intermediate (board c)) := by
  rw [crossed,installed,second]

end Rule30.TrackBeaconLaunch
