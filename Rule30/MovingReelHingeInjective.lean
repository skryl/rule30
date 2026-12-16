import Rule30.MovingReelHingeRun

/-!
The initial encoding separates distinct states even when one or both
orbits trigger the local detector.
-/
namespace Rule30.MovingReel.Hinge
open Needle (word alphabet)
open Spool (bits width)
open Clasp (closed)

variable {m : Nat} (r : Fin m)
variable (s : Two.Config (Fin m))

theorem before : (front (word s)).length+1=(word s).length := by
  rw [base,both,left,right,high,high,Needle.length]
  have := count s.x
  have := count s.y
  simp;omega

theorem coded :
    (tape r (word s)).length+1=
      (word s).length+width (Spool.alphabet (alphabet m))*(3*(word s).length+5) := by
  rw [tape,List.length_append,body,List.length_map,Spool.span,frames,cost,←before]
  have d := before s
  omega

theorem last : closed (tape r (word s)) := by
  let a := Spool.alphabet (alphabet m)
  let v := frames r (word s)
  have g : 0<v.length := by unfold v frames;rw [cost];omega
  have h : bits a v≠[] := by
    intro e
    have d := congrArg List.length e
    rw [List.length_nil,Spool.span] at d
    exact (Nat.ne_of_gt (Nat.mul_pos (by unfold Spool.width;omega) g)) d
  change closed (front _++(bits a v).map some)
  have e : (bits a v).getLast?=some ((bits a v).getLast h) := List.getLast?_eq_getLast h
  simp [closed,e]

theorem injective (t : Two.Config (Fin m)) (h : row r (word s)=row r (word t)) : s=t := by
  have e := Clasp.distinct (last r s) (last r t) h
  have d := coded r s
  rw [e,coded] at d
  have l : (word s).length=(word t).length := by
    by_cases g : (word s).length≤(word t).length
    · have := Nat.mul_le_mul_left (width (Spool.alphabet (alphabet m)))
        (show 3*(word s).length+5≤3*(word t).length+5 by omega)
      omega
    have := Nat.mul_le_mul_left (width (Spool.alphabet (alphabet m)))
      (show 3*(word t).length+5≤3*(word s).length+5 by omega)
    omega
  rw [tape,tape] at e
  have g := List.append_inj_right e (by have := before s;have := before t;omega)
  rw [body,body,List.map_inj_right (fun _ _=>Option.some.inj)] at g
  have q : Spool.install (alphabet m) (word s) (route r (word s))=
      Spool.install (alphabet m) (word t) (route r (word t)) := congrArg Nine.train g
  have eq : word s=word t := by
    apply List.ext_getElem l
    intro i a b
    have j := Spool.old (alphabet m) (word s) (route r (word s)) (Nat.le_of_lt a)
    rw [q,Spool.old _ _ _ (Nat.le_of_lt b),List.getElem?_eq_getElem b,
      List.getElem?_eq_getElem a] at j
    exact Option.some.inj (Option.some.inj j.symm)
  exact Option.some.inj ((Needle.decode s).symm.trans
    ((congrArg Needle.read eq).trans (Needle.decode t)))

end Rule30.MovingReel.Hinge
