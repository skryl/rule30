import Rule30.BobbinRelayRailTwinStagePack

/-!
After a positive rear count, every seam has the same thirteen-trit header.
The raw suffix at tick zero is therefore determined by the unused stock alone.
In particular, identical tails at adjacent seams give an exact exterior period.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false

def raw (s : Tape) := Repeat.unscan (pulse.take 13) s

theorem suffix {x s : Tape} {n i j : Nat} {f r : Trace}
    (h : Pair (steps x 13) n f r i j) (positive : 0<j)
    (d : drop (steps x 13) n=s) : drop x n=raw s := by
  cases j with
  | zero => omega
  | succ j =>
    have u := (At.take (a:=pulse) (b:=train pulse r j) h.backward).1
    have v : trace (steps x 13) n 13=pulse.take 13 :=
      (At.take (a:=pulse.take 13) (b:=pulse.drop 13) u).1
    rw [raw,←d,Repeat.before,v,Repeat.unpacked]

theorem periodic_from {x : Tape} {n l : Nat} (h : drop x (n+l)=drop x n) :
    Repeats x n l := by
  intro i hi
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show n+z+l=n+l+z by omega]
  exact congrFun h z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
