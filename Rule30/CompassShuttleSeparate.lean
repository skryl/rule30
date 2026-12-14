import Rule30.CompassShuttleTrial

/-!
Different source words give different complete moving launch rows.
The proof uses only the periods of finite bands and the digit code.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Shuttle
open Pulse (Word)
open HeadPilot (q live)
open Ring (row launch scale body)

theorem ordered {s t : Nat} (a : s≤t) (g : live s=live t) : s=t := by
  have u : q.matchesAt (live (s+(t-s))) (live s) t=true := by
    rw [Nat.add_sub_of_le a,←g,q.band]
    exact fun _ _ _ => rfl
  rw [Ring.same,q.period] at u
  by_cases z : s=t
  · exact z
  have := Nat.le_of_dvd (show 0<t-s by omega) u
  have f : t<2^t := Nat.lt_two_pow_self
  omega

theorem injective {s t : Nat} (g : live s=live t) : s=t := by
  by_cases z : s≤t
  · exact ordered z g
  exact (ordered (by omega) g.symm).symm

theorem bodyUnique {u v : Word} (a : body u=body v) : u=v := by
  induction u generalizing v with
  | nil =>
    by_cases z : v=[]
    · exact z.symm
    have := Ring.large z
    rw [body] at a;omega
  | cons b w ih =>
    cases v with
    | nil =>
      have := Ring.heavy b w
      rw [show body []=12 from rfl] at a;omega
    | cons c v =>
      have h : body (b::w)%13=body (c::v)%13 := congrArg (·%13) a
      rw [Ring.reduced,Ring.reduced,List.head?_cons,List.head?_cons] at h
      have r : b=c := by cases b <;> cases c <;> first | rfl | contradiction
      have p := Ring.digits b w.head?
      have m := Ring.digits c v.head?
      rw [body,body] at a
      rw [ih (v:=v) (by omega),r]

theorem distinct {j : Nat} {u v : Word} (g : row j u=row j v) : u=v := by
  have e : launch j u=launch j v := injective g
  rw [launch,launch] at e
  have := Nat.eq_of_mul_eq_mul_left (Ring.positive j) e
  exact bodyUnique (by omega)

theorem sameEnding {j a : Nat} {u : Word} {b : Bool}
    (h : Find (row j (u++[b])) (j+u.length) a) :
    q.after (row j (u++[b])) a=live (scale (j+u.length)*208) := by
  obtain ⟨_,f,g,_⟩ := through j u b
  rw [(unique h f).2]
  exact g

end Rule30.Rotor.Front.Pair.Compass.Shuttle
