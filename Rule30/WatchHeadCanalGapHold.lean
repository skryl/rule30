import Rule30.WatchHeadCanalGapController
import Rule30.WatchHeadCanalCompareHistory
import Rule30.Plan.Pinned

/-! A finite run of high western inputs forces the six least
eastern sites to a common alternating prefix. We compare only
the high interval with a stationary left boundary. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
open Watched.Control (Rail pairs shove)
open Plan.Pinned
open Compare (Clear)

def pin (x : Row) : Row := fun i => if i≤0 then decide (i%2=0) else x i

theorem held (x : Row) : Held (pin x) 0 := by
  apply pin_of_alternating
  refine ⟨rfl,?_⟩
  intro j h
  rw [pin,pin,if_pos (by omega),if_pos h]
  by_cases a : j%2=0
  · simp [a,show (j-1)%2=1 by omega]
  simp [a,show (j-1)%2=0 by omega]

variable {n t : Nat} {x : Row} {bs : List Bool}

theorem hold (p : West x (List.replicate n true++bs)) (l : t≤n) :
    Clear x t ∧ West (run x t) (List.replicate (n-t) true++bs) ∧
    ∀ i : Int, 0<i → run x t i=run (pin x) t i := by
  induction t with
  | zero =>
    refine ⟨fun _ h => by omega,p,fun i h => ?_⟩
    simp [run,pin,Int.not_le.mpr h]
  | succ t ih =>
    obtain ⟨a,w,e⟩ := ih (by omega)
    rw [show n-t=n-(t+1)+1 by omega,List.replicate_succ,List.cons_append] at w
    have z : ¬hit (run x t) 0 := by simp [hit,w.head]
    refine ⟨?_,w.step z,?_⟩
    · intro u r f
      rcases Nat.lt_or_eq_of_le (show u≤t by omega) with g|rfl
      · exact a u g f
      exact z ((atZero _).mp f)
    intro i q
    have s : run x t (i-1)=run (pin x) t (i-1) := by
      by_cases h : i-1=0
      · rw [h,w.head,held x t]
      exact e _ (by omega)
    rw [run,run,Rule30.step,Rule30.step,s,e _ q,e _ (by omega)]

private theorem two (x : Row) (i : Nat) (l : i≤2) :
    run (pin x) 27 (1+2*↑i)=false ∧ run (pin x) 27 (2+2*↑i)=true := by
  have a := nine ((spread (held x) i).after (18-9*i))
  rw [←run_add,←run_add,show 9*i+(18-9*i+9)=27 by omega,
    show (0:Int)+2*↑i+1=1+2*↑i by omega,show (0:Int)+2*↑i+2=2+2*↑i by omega] at a
  exact a

theorem shield (p : West x (List.replicate 27 true++bs)) :
    Clear x 27 ∧ West (run x 27) bs ∧ Packet.Has (run x 27) 1 6 42 := by
  obtain ⟨a,b,e⟩ := hold p (Nat.le_refl _)
  refine ⟨a,b,?_⟩
  intro i l
  rw [e _ (by omega)]
  have u := two x (i/2) (by omega)
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact u.1.symm
  · exact u.2.symm
  · exact u.1.symm
  · exact u.2.symm
  · exact u.1.symm
  · exact u.2.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
