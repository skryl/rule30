import Rule30.DoubleRelayBobbinTrackRetryDuel

/-! A single-column test for both parities of a westbound collision.
Wait for the first high. Accept if that high begins 110. A blocker at
the first western position forces 10 and at the next position forces
111. There is no input from an adjacent column or a flight timer. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open Rotor.Front.Pair.Compass
open Queue (Panel)
open HeadContact (Clear)
set_option Elab.async false

def First (x : Row) (i : Int) (t : Nat) :=
  run x t i=true ∧ ∀a,a<t → run x a i=false

def Mark (x : Row) (i : Int) :=
  ∃t,First x i t ∧ run x (t+1) i=true ∧ run x (t+2) i=false

private theorem western (x : Row) (t : Nat) (i : Int)
    (h : ∀k,i-↑t<k → k≤i+↑t → x k=false) : run x t i=x (i-↑t) := by
  induction t generalizing i with
  | zero => simp [run]
  | succ t ih =>
    have c : run x t i=false := CopperGuard.blankCone (fun k a b => h k (by omega) (by omega))
    have d : run x t (i+1)=false := CopperGuard.blankCone (fun k a b => h k (by omega) (by omega))
    rw [run,Rule30.step,c,d,ih _ (fun k a b => h k (by omega) (by omega)),
      show i-1-↑t=i-↑(t+1:Nat) by omega]
    simp [localRule]

variable {x : Row} {s : Int} {d : Nat}
    (p : x s=true) (g : Clear x s (2*d+1))
include p g

theorem initial : First x (s-↑d) d := by
  constructor
  · by_cases e : d=0
    · simpa [e,run]
    have h := (HeadContact.reaches_iff p).mpr g (2*d) (by omega) (by omega)
    rw [(HeadContact.pair ..).1] at h
    simpa using h
  intro i l
  exact CopperGuard.blankCone (fun z a b => g z (by omega) (by omega))

theorem second_bit : run x (d+1) (s-↑d)=(!x (s-↑(2*d:Nat)-1)) := by
  have u := western x d (s-↑d-1) (fun z l r => g z (by omega) (by omega))
  rw [run,Rule30.step,(initial p g).1,u,show s-↑d-1-↑d=s-↑(2*d:Nat)-1 by omega]
  simp [localRule]

theorem third_bit (a : x (s-↑(2*d:Nat)-1)=false) :
    run x (d+2) (s-↑d)=x (s-↑(2*d:Nat)-2) := by
  have u : run x d (s-↑d-1-1)=x (s-↑(2*d:Nat)-2) := by
    rw [western,show s-↑d-1-1-↑d=s-↑(2*d:Nat)-2 by omega]
    intro z l r
    by_cases h : z=s-↑(2*d:Nat)-1
    · rwa [h]
    exact g z (by omega) (by omega)
  have v : run x (d+1) (s-↑d-1)=(!x (s-↑(2*d:Nat)-2)) := by
    rw [run,Rule30.step,Int.sub_add_cancel,(initial p g).1,u]
    simp [localRule]
  rw [run,Rule30.step,second_bit p g,a,v]
  simp [localRule]

theorem precise {a : Nat} (h : a≤d) :
    Mark (run x a) (s-↑d) ↔ x (s-↑(2*d:Nat)-1)=false ∧ x (s-↑(2*d:Nat)-2)=false := by
  have z : First (run x a) (s-↑d) (d-a) := by
    constructor
    · rw [←run_add,Nat.add_sub_of_le h];exact (initial p g).1
    intro i l
    rw [←run_add];exact (initial p g).2 _ (by omega)
  have eq (t : Nat) (u : First (run x a) (s-↑d) t) : t=d-a := by
    by_cases b : t<d-a
    · exact False.elim (Bool.false_ne_true ((z.2 t b).symm.trans u.1))
    by_cases c : d-a<t
    · exact False.elim (Bool.false_ne_true ((u.2 _ c).symm.trans z.1))
    omega
  constructor
  · rintro ⟨t,u,v,w⟩
    rw [eq t u,←run_add,show a+(d-a+1)=d+1 by omega,second_bit p g] at v
    have m : x (s-↑(2*d:Nat)-1)=false := by simpa using v
    rw [eq t u,←run_add,show a+(d-a+2)=d+2 by omega,third_bit p g m] at w
    exact ⟨m,w⟩
  rintro ⟨u,v⟩
  refine ⟨_,z,?_,?_⟩
  · rw [←run_add,show a+(d-a+1)=d+1 by omega,second_bit p g,u];rfl
  rw [←run_add,show a+(d-a+2)=d+2 by omega,third_bit p g u,v]

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
