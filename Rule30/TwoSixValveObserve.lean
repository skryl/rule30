import Rule30.TwoSixValveRun

/-!
A strip observer for the padded installation. The first five slots
serve solely to prepare the head. Soundness holds at every tick,
including all partial writes, and for strips of every length.
-/
namespace Rule30.Two.Six.Valve
open Ray (Table)
open Log (Entry valid)
open Pilot.Cone (accepts)
open Rail (arity program source key test number recover original unique Window clip)

def trusted (v : List Bool) := (Rail.text v).drop 5

def check {m : Nat} (p : Table m) (a : Entry m) (v : List Bool) :=
  Log.clean a && (key p a).isPrefixOf (trusted v) && test p a v

def observe (v : List Bool) :=
  let s := trusted v
  let m := arity s
  decide (10≤v.length) && check (program s m) (source s m) v

variable {m : Nat} {v : List Bool}

theorem witness (v : List Bool) :
    observe v=true ↔ 10≤v.length ∧ ∃ m, ∃ p : Table m, ∃ a : Entry m,
      valid a ∧ key p a<+:trusted v ∧ test p a v=true := by
  constructor
  · simp only [observe,check,Bool.and_eq_true,decide_eq_true_eq,Log.clean_iff,
      List.isPrefixOf_iff_prefix]
    rintro ⟨l,⟨g,h⟩,a⟩
    exact ⟨l,_,_,_,g,h,a⟩
  rintro ⟨l,m,p,a,g,h,b⟩
  rw [observe,number h g]
  simp only [recover h g,original h g,check,(Log.clean_iff _).mpr g,
    List.isPrefixOf_iff_prefix.mpr h,b,decide_eq_true l,Bool.true_and]

variable (p : Table m) (c : Ray.State m)

theorem drop {xs ys : List Bool} (h : xs<+:ys) : xs.drop 5<+:ys.drop 5 := by
  obtain ⟨u,rfl⟩ := h
  by_cases l : 5≤xs.length
  · exact ⟨u,(List.drop_append_of_le_length l).symm⟩
  rw [List.drop_eq_nil_of_le (by omega)]
  exact List.nil_prefix

theorem unpad (w : List Bool) : (padded w).drop 5=w := by
  change (pad++w).drop pad.length=w
  exact List.drop_left

theorem reload {w : List Bool} (h : padded w<+:Rail.text v) : w<+:trusted v := by
  have d := drop h
  rw [unpad] at d
  exact d

theorem sound (t : Nat) (h : Window (run (Rail.encoder.row (padded (Log.input p c))) t) v)
    (g : observe v=true) : Halts (Two.step p) (Two.stopped p) c := by
  obtain ⟨l,k,q,b,a,u,e⟩ := (witness v).mp g
  obtain ⟨z,f,r⟩ := h.compatible l
  have j : key p (Finite.initial c)<+:z.drop 5 := by
    rw [←unpad (key p (Finite.initial c))]
    exact drop f
  obtain ⟨s,d,o⟩ := unique j (Log.valid.initial c) (u.trans (drop r)) a
  subst k
  have m := eq_of_heq d
  have n := eq_of_heq o
  subst q b
  have out := Pilot.Cone.accepted e
  rw [Finite.read] at out
  exact (Six.equivalent p c).mpr out

theorem by_route (n : Nat)
    (e : Finite.stopped p (iterateSource (Finite.step p) (Finite.initial c) n))
    (a : key p (Finite.initial c)<+:trusted v) (g : 10≤v.length) (u : n<v.length)
    (r : Rail.Early.route p (Log.cell (clip v) (Ray.ROM.length m)) 0 (Finite.initial c) n) :
    observe v=true := by
  refine (witness v).mpr ⟨g,m,p,_,Log.valid.initial c,a,?_⟩
  obtain ⟨b,xs,k,w,f,h⟩ := Rail.Early.complete r u (Log.valid.initial c) e
  rw [test,w,accepts,f]
  exact (Pilot.Cone.agrees_iff ..).mpr h

end Rule30.Two.Six.Valve
