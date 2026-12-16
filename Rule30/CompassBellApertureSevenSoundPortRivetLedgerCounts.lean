import Rule30.CompassBellApertureSevenSoundPortRivetLedgerVeto
import Rule30.CompassBellApertureSevenSoundPortRivetLedgerSource

/-! One packet for each datum in the two original fields.
For a first field with at least as many ones, the physical first
missing beat is equivalent to actual source exhaustion. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger

def invert (v : Data) := v.map Bool.not
def inputs (u v : Data) := u++invert v
def compare (n : Nat) (u v : Data) := seed n v.length (inputs u v)

theorem negated (v : Data) : (invert v).count true+v.count true=v.length := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    unfold invert at *
    rw [List.map_cons,List.count_cons,List.count_cons,List.length_cons]
    cases b <;> simp <;> omega

theorem size (u v : Data) : (inputs u v).length=u.length+v.length := by simp [inputs,invert]

theorem total (u v : Data) :
    (inputs u v).count true+v.count true=u.count true+v.length := by
  rw [inputs,List.count_append,Nat.add_assoc,negated]

theorem ordered (n : Nat) (u v : Data) (l : v.count true≤u.count true) :
    (Sound.alarmBit.eventually (compare n u v) ↔ exhausts u v) ∧
    ((∃i,Meter.Thirteen.alarm (run (compare n u v)) i) ↔ exhausts u v) ∧
    Pin.Verdict (run (compare n u v)) (due (u.length+v.length) v.length) n
      (decide (u.count true≠v.count true)) := by
  have e := total u v
  have z : v.length≤(inputs u v).count true := by omega
  have q : v.length<(inputs u v).count true ↔ u.count true≠v.count true := by omega
  have a := signals n z
  have b := verdict n z
  have g : decide (v.length<(inputs u v).count true)=decide (u.count true≠v.count true) := by
    apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,decide_eq_true_eq,q]
  rw [q,←halts] at a
  rw [g,size] at b
  exact ⟨a.1,a.2,b⟩

theorem leftTap (n : Nat) (a b v : Data) (d : Bool) :
    let u:=a++d::b
    let j:=launch n (u.length+v.length) v.length
    run (compare n u v) (time a) (site j a)=d := by
  dsimp only
  rw [compare,←size,inputs,List.append_assoc,List.cons_append]
  exact symbol _ _ _ _ _

theorem rightTap (n : Nat) (u a b : Data) (d : Bool) :
    let v:=a++d::b
    let j:=launch n (u.length+v.length) v.length
    run (compare n u v) (time (inputs u a)) (site j (inputs u a))=(!d) := by
  dsimp only
  rw [compare,←size,inputs,invert,List.map_append,List.map_cons,←List.append_assoc]
  exact symbol _ _ _ _ _

theorem decisive (n : Nat) (u v : Data) (l : u.count true=v.count true+1)
    (a b : Data) (h : inputs u v=a++true::b) :
    let x:=compare n u v
    let p:=site (launch n (u.length+v.length) v.length) a
    run x (time a) p=true ∧
    Pin.Ring (run x) (due (u.length+v.length) v.length) n ∧
    Pin.Rest (Pin.change x p (time a)) := by
  have q := total u v
  rw [h] at q
  dsimp only
  rw [compare,←size,h]
  exact veto (u:=a) (v:=b) n (by omega)

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
