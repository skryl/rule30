import Rule30.TwoSixRailObserve
import Rule30.TwoSixPilotLimit

/-!
A single fixed four-label program prevents a uniform spatial bound.
For every width there are two equal-length inputs with opposite
halting answers and identical complete histories in that right-moving
strip. Even an arbitrary temporal rule on the strip cannot distinguish
the two. This is specific to the installation and reference frame.
-/
namespace Rule30.Two.Six.Rail
open Rotor.Front.Pair.Compass.Bell.Port (Lane)
open Pilot.Limit (table yes no HaltsHere common)

theorem distance (c : Lane) (w : List Bool) :
    (c.write w).a≤c.a-↑w.length := by
  induction w generalizing c with
  | nil => simp [Lane.write]
  | cons b w ih =>
    have := ih (c.put b)
    have := (c.put_range b).2
    rw [Lane.write,List.length_cons]
    omega

theorem higher {w v : List Bool} (h : w<+:v) (i : Int) (l : 5-↑w.length≤i) :
    (install v).row i=(base.write w).x i := by
  obtain ⟨z,rfl⟩ := h
  have e : (base.write w).a≤5-↑w.length := distance _ _
  have f := ((base.write w).write_range z).2
  simp only [install,line,Lane.write_append]
  exact (((base.write w).write z).put_above true i (by omega)).trans
    ((base.write w).write_above z i (by omega))

theorem agree {w v : List Bool} {n : Nat} (a : n≤w.length) (b : n≤v.length)
    (g : ∀ i (l : i<n), w[i]'(Nat.lt_of_lt_of_le l a)=v[i]'(Nat.lt_of_lt_of_le l b))
    (t : Nat) (j : Int) (e : 5-↑n+↑t≤j) :
    run (encoder.row w) t j=run (encoder.row v) t j := by
  have u : w.take n=v.take n := by
    apply List.ext_getElem
    · simp [List.length_take,Nat.min_eq_left a,Nat.min_eq_left b]
    intro i l _
    have d : i<n := by rw [List.length_take] at l;omega
    rw [List.getElem_take,List.getElem_take,g i d]
  have k : v.take n<+:w := by rw [←u];exact List.take_prefix ..
  have q : ∀ i≥(5-↑n:Int),(install w).row i=(install v).row i := by
    intro i l
    have y : 5-↑(v.take n).length≤i := by rw [List.length_take,Nat.min_eq_left b];exact l
    exact (higher k i y).trans (higher (List.take_prefix ..) i y).symm
  have z := Ruler.same q t (j-↑t) (by omega)
  rw [physical,physical]
  rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at z

def strip (n : Nat) (c : Ray.State 3) (t : Nat) (j : Fin n) :=
  run (encoder.row (Log.input table c)) t (14+↑t-↑j.val)

theorem indistinguishable (k : Nat) :
    strip (10+common k) (yes k)=strip (10+common k) (no k) := by
  funext t j
  apply agree (Pilot.Limit.enough k) (by rw [←Pilot.Limit.width_eq];exact Pilot.Limit.enough k)
    (fun _ l => Pilot.Limit.same_bit l)
  omega

theorem unbounded (n : Nat) (D : (Nat → Fin n → Bool) → Prop) :
    ¬∀ c, HaltsHere c ↔ D (strip n c) := by
  intro h
  have e : strip n (yes n)=strip n (no n) := by
    funext t j
    have a := indistinguishable n
    have b : j.val<10+common n := by unfold common;omega
    exact congrFun (congrFun a t) ⟨j.val,b⟩
  have u := (h (yes n)).mp (Pilot.Limit.positive _)
  rw [e] at u
  exact Pilot.Limit.negative n ((h (no n)).mpr u)

end Rule30.Two.Six.Rail
