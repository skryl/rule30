import Rule30.CouplerPlate

/-! Finite projections at a Canal station. A fresh arbitrary eastern bit
is allowed on every transition. The final test asks only for a hit. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Station

def signal : Nat → Stage → List Stage → Bool
  | p,d,[] => !clock p && d.free.all (fun v => (d.val v).testBit 0)
  | p,d,e::es => d.valid e p && signal (p+1) e es

theorem contact {x : Row} {b : Int} {t : Nat} {d : Stage} {ds : List Stage}
    (h : Lower x b t) (p : d.holds x b) (q : signal t d ds=true) :
    First x b ds.length := by
  induction ds generalizing x t d with
  | nil =>
    obtain ⟨v,hv,k⟩ := p
    rw [signal,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at q
    have a := k 0 (by simp [Stage.width])
    rw [Int.natCast_zero,Int.add_zero] at a
    exact ⟨⟨h.current.trans q.1,a.symm.trans (q.2 _ hv)⟩,fun i hi => by simp at hi⟩
  | cons e es ih =>
    rw [signal,Bool.and_eq_true] at q
    obtain ⟨a,f,k⟩ := Stage.advance h p q.1
    obtain ⟨r,y⟩ := ih f k q.2
    rw [List.length_cons,show es.length+1=1+es.length by omega]
    refine ⟨?_,?_⟩
    · rw [run_add]
      exact r
    intro i hi
    cases i with
    | zero => exact a
    | succ i =>
      rw [show i+1=1+i by omega,run_add]
      exact y _ (by omega)

end Station
end Rule30.Coupler
