import Rule30.TwoReachMonitorFront

/-!
Physical time-dependent observations, every tick. A probe sees the
entire moving half-line ending immediately before site w. Setting
w=6 includes every detector with relative rightmost site at most +5.
-/
namespace Rule30.Two.Reach.Monitor
open Recurrent (frame translate)
open Feedback.Five (Held slot)
variable {α : Type}

def screen (w : Nat) (x : Row) (t : Nat) : Row :=
  fun i => if i<w then run x t (i-↑(6*t/13)) else false

def seen (w : Nat) (probe : Nat → Row → Bool) (x : Row) (t : Nat) :=
  probe t (screen w x t)

def sample (w : Nat) (probe : Nat → Row → Bool) (x : Row) (k : Nat) :=
  (List.range 39).any fun j => seen w probe x (39*k+j)

theorem sample_iff (w : Nat) (probe : Nat → Row → Bool) (x : Row) :
    (∃ k, sample w probe x k=true) ↔ ∃ t, seen w probe x t=true := by
  simp only [sample,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨k,j,_,e⟩
    exact ⟨_,e⟩
  rintro ⟨t,e⟩
  exact ⟨t/39,t%39,by omega,by rwa [show 39*(t/39)+t%39=t by omega]⟩

theorem shifted (x : Row) (k j : Nat) (i : Int) :
    run x (39*k+j) (i-↑(6*(39*k+j)/13))=
      run (frame x (3*k)) j (i-↑(6*j/13)) := by
  unfold frame
  rw [translate,show 13*(3*k)=39*k by omega,← run_add]
  congr 1
  omega

namespace Tape
variable (t : Tape α)

def Width (delay w : Nat) :=
  ∀ x y k, t.cutoff x+delay≤k → t.cutoff y+delay≤k → t.packetAt x k=t.packetAt y k →
    ∀ j : Nat, j<39 → ∀ i : Int, i < ↑w-↑(6*j/13) →
      run (frame (t.row x) (3*k)) j i=run (frame (t.row y) (3*k)) j i

theorem full_width : t.Width 0 6 := by
  intro x y k l h e j hj i hi
  have z := t.window l h e
  have u := First.Dense.next (First.Dense.visit (t.input x) (t.seed x) k).2
  apply Front.forced (x:=frame (t.row x) (3*k)) u _ j hj i hi
  intro r hr
  have q := congrFun z r
  rwa [view,view,if_pos hr,if_pos hr] at q

def inspect {delay w : Nat} (u : t.Width delay w) (probe : Nat → Row → Bool) :
    Orbit α (Fin 5) where
  cutoff x := t.cutoff x+delay
  state := t.packetAt
  signal x := sample w probe (t.row x)
  follows x y k l h e := by
    constructor
    · have eq (j : Nat) (g : j<39) :
          seen w probe (t.row x) (39*k+j)=seen w probe (t.row y) (39*k+j) := by
        unfold seen
        apply congrArg
        funext i
        rw [screen,screen,shifted,shifted]
        split
        · exact u x y k l h e j g _ (by omega)
        rfl
      rw [sample,sample,Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
      simp only [List.mem_range]
      constructor
      · rintro ⟨j,g,z⟩
        exact ⟨j,g,(eq j g).symm.trans z⟩
      rintro ⟨j,g,z⟩
      exact ⟨j,g,(eq j g).trans z⟩
    unfold packetAt at *
    rw [Barrington.Edits.step_reg,Barrington.Edits.step_reg,t.tail x y k (by omega) (by omega),e]

theorem all_ticks {delay w : Nat} (u : t.Width delay w) (probe : Nat → Row → Bool) :
    ∃ (v : List α) (a : ((t.inspect u probe).monitor (Orbit.full _)).Advice v),
      v.length≤5 ∧ ∀ x, Device.answer a x=true ↔ ∃ j, seen w probe (t.row x) j=true := by
  obtain ⟨v,a,l,h⟩ := Orbit.finite (t.inspect u probe)
  exact ⟨v,a,l,fun x => (h x).trans (sample_iff _ _ _)⟩

end Tape
end Rule30.Two.Reach.Monitor
