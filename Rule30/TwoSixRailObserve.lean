import Rule30.TwoSixRailEarly

/-!
A uniform Boolean observer on any finite word beginning at the
moving right edge and read toward the left. Short windows, arbitrary
ages and partially written records are covered by soundness. At a
halting checkpoint every sufficiently wide window succeeds, and
this recurs with a known period. No left boundary is measured.
-/
namespace Rule30.Two.Six.Rail
open Ray (Table)
open Log (Entry valid)
open Pilot.Cone (accepts)

def test {m : Nat} (p : Table m) (a : Entry m) (v : List Bool) :=
  accepts p (Finite.view a) (Early.scan p (Log.cell (clip v) (Ray.ROM.length m)) 0
    a.2.length v.length)

def check {m : Nat} (p : Table m) (a : Entry m) (v : List Bool) :=
  Log.clean a && (key p a).isPrefixOf (text v) && test p a v

def observe (v : List Bool) :=
  let s := text v
  let m := arity s
  decide (10≤v.length) && check (program s m) (source s m) v

variable {m : Nat} {v : List Bool}

theorem witness (v : List Bool) :
    observe v=true ↔ 10≤v.length ∧ ∃ m, ∃ p : Table m, ∃ a : Entry m,
      valid a ∧ key p a<+:text v ∧ test p a v=true := by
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

theorem sound (t : Nat) (h : Window (run (encoder.row (Log.input p c)) t) v)
    (g : observe v=true) : Halts (Two.step p) (Two.stopped p) c := by
  obtain ⟨l,k,q,b,a,u,e⟩ := (witness v).mp g
  obtain ⟨z,f,r⟩ := h.compatible l
  have j : key p (Finite.initial c)<+:z := f
  obtain ⟨s,d,o⟩ := unique j (Log.valid.initial c) (u.trans r) a
  subst k
  have m := eq_of_heq d
  have n := eq_of_heq o
  subst q b
  have out := Pilot.Cone.accepted e
  rw [Finite.read] at out
  exact (Six.equivalent p c).mpr out

theorem by_route (n : Nat)
    (e : Finite.stopped p (iterateSource (Finite.step p) (Finite.initial c) n))
    (a : key p (Finite.initial c)<+:text v) (g : 10≤v.length) (u : n<v.length)
    (r : Early.route p (Log.cell (clip v) (Ray.ROM.length m)) 0 (Finite.initial c) n) :
    observe v=true := by
  refine (witness v).mpr ⟨g,m,p,_,Log.valid.initial c,a,?_⟩
  obtain ⟨b,xs,k,w,f,h⟩ := Early.complete r u (Log.valid.initial c) e
  rw [test,w,accepts,f]
  exact (Pilot.Cone.agrees_iff ..).mpr h

theorem complete (n : Nat)
    (e : Finite.stopped p (iterateSource (Finite.step p) (Finite.initial c) n))
    (d : Nat) (h : Window (run (encoder.row (Log.input p c)) (repeatAt p c n d)) v)
    (g : extent p c n≤v.length) : observe v=true := by
  have l : radius (Log.input p c).length<v.length := by unfold extent at g;omega
  have t : n<v.length := by unfold extent at g;omega
  exact by_route p c n e (h.recovered l) (by unfold radius at l;omega) t
    (Early.history_route (stamped p c n d h g).left (Log.valid.initial c))

theorem single_window :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ t v, Window (run (encoder.row (Log.input p c)) t) v ∧ observe v=true := by
  constructor
  · intro a
    obtain ⟨n,e⟩ := (Finite.equivalent p c).mp a
    have h := window (Log.input p c) (repeatAt p c n 0) (extent p c n)
    exact ⟨_,_,h,complete p c n e 0 h (by rw [grab,List.length_ofFn];omega)⟩
  rintro ⟨t,v,h,g⟩
  exact sound p c t h g

theorem recurring :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ a b j, ∀ d v, Window (run (encoder.row (Log.input p c)) (a+2^j*d)) v →
        b≤v.length → observe v=true := by
  constructor
  · intro a
    obtain ⟨n,e⟩ := (Finite.equivalent p c).mp a
    exact ⟨date p c n,extent p c n,last p c n+1,fun d _ h l => complete p c n e d h l⟩
  rintro ⟨a,b,j,h⟩
  have g := window (Log.input p c) (a+2^j*0) b
  exact sound p c _ g (h _ _ g (by rw [grab,List.length_ofFn];omega))

end Rule30.Two.Six.Rail
