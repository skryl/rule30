import Rule30.CompassBellApertureSevenSoundPortRivetRailControl

/-! All four maps on a bit are available. For an arbitrary
binary operation and an input datum, use the two entries of
its truth table with that datum. This implements a left fold. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Rail

def instruction (f : Bool → Bool) : Op := (!f true,f false == f true)
def encode (f : Bool → Bool → Bool) (d : Bool) := instruction (fun r=>f r d)
def toggle (d : Bool) : Op := (d,false)
def odd (w : List Bool) := decide (w.count true%2=1)

theorem apply (f : Bool → Bool) (r : Bool) : act (instruction f) r=f r := by
  cases r <;> unfold act instruction <;> cases f true <;> cases f false <;> decide

theorem fold (f : Bool → Bool → Bool) (w : List Bool) (r : Bool) :
    evaluate (w.map (encode f)) r=w.foldl f r := by
  induction w generalizing r with
  | nil => rfl
  | cons d w ih => rw [List.map_cons,evaluate,encode,apply,ih,List.foldl_cons]

theorem binary (n : Nat) (f : Bool → Bool → Bool) (w : List Bool) (x : Row) :
    Pin.Verdict (run (install n (w.map (encode f)) x)) (8*w.length) n
      (w.foldl f (x (origin w.length n))) := by
  have h := result n (w.map (encode f)) x
  rwa [answer,ticks,List.length_map,fold] at h

theorem command (d r : Bool) : act (toggle d) r=(d ^^ r) := by
  cases d <;> cases r <;> rfl

theorem parity (w : List Bool) (r : Bool) :
    evaluate (w.map toggle) r=(odd w ^^ r) := by
  induction w generalizing r with
  | nil => simp [odd,evaluate]
  | cons d w ih =>
    rw [List.map_cons,evaluate,ih,command]
    have a : odd (d::w)=(odd w ^^ d) := by
      cases d
      · simp [odd]
      apply Bool.eq_iff_iff.mpr
      simp [odd,List.count_cons]
      omega
    rw [a,Bool.xor_assoc]

theorem each (n : Nat) (u v : List Bool) (d : Bool) (x : Row) :
    let w:=u++d::v
    let m:=location w.length n u.length
    let y:=install n (w.map toggle) x
    let r:=odd w ^^ x (origin w.length n)
    run y (8*u.length) (m-2)=d ∧
    Pin.Verdict (run y) (8*w.length) n r ∧
    Pin.Verdict (Pin.change y (m-2) (8*u.length)) (8*w.length) n (!r) := by
  have a := test n (u.map toggle) (v.map toggle) (toggle d) x
  have b := result n ((u++d::v).map toggle) x
  have c := operand n (u.map toggle) (v.map toggle) (toggle d) x false
  have e : ∀p : Program,∀q : List Bool,∀r : Bool,
      evaluate (p++toggle (!d)::q.map toggle) r=(!evaluate (p++toggle d::q.map toggle) r) := by
    intro p q r
    rw [append,append,evaluate,evaluate,parity,parity,command,command]
    cases odd q <;> cases evaluate p r <;> cases d <;> decide
  rw [answer,show change (toggle d) false=toggle (!d) from rfl,e] at c
  rw [answer,parity] at b
  have f := congrArg Prod.fst a.1
  simp only [read,toggle,ticks,List.length_map,List.length_append,List.length_cons] at f
  simp only [control,Bool.toNat_false,Int.natCast_zero,Int.add_zero,ticks,
    List.length_map,List.length_append,List.length_cons] at c
  simp only [ticks,List.length_map] at b
  refine ⟨?_,b,?_⟩
  · simpa only [List.map_append,List.map_cons,List.length_append,List.length_cons] using f
  rw [←parity]
  simpa only [List.map_append,List.map_cons,List.length_append,List.length_cons] using c

end Rail

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
