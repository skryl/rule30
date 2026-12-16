import Rule30.CouplerWindowIntervention
import Rule30.CouplerWindowSwitch
import Rule30.CouplerWindowStrip

/-! A causal phase-nine release has literal pattern 11110011.
An uncollided Copper low has the wrong two eastern neighbors. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry
open Rotor.Front.Pair.Compass
namespace Window

def Causal (x : Row) (b : Int) :=
  First x b 2 ∧ ∃ y, Matches x y b ∧ ¬First y b 2

def signature (x : Row) (b : Int) :=
  Triple x b ∧ x (b+1)=true ∧ x (b+2)=false ∧ x (b+3)=false ∧
    x (b+4)=true ∧ x (b+5)=true

def raise (x : Row) (b : Int) : Row :=
  fun i => if i=b+3 then true else x i

variable {x : Row} {b : Int} {p : Nat}

theorem Primed.atContact (h : Primed x b p) (f : First x b 2) : p%13=9 := by
  have a := h.wait f.2
  have e : (p+2)%13=11 := by
    apply Classical.byContradiction
    intro n
    exact (transition a.1 a.2 n).1 f.1
  omega

theorem Primed.nine (h : Primed x b p) (r : p%13=9) : Primed x b 9 := by
  have d := h.2
  rw [bound,depth,r] at d
  exact ⟨h.1.phase r,d⟩

theorem Primed.characterize (h : Primed x b p) :
    Causal x b ↔ signature x b := by
  constructor
  · rintro ⟨f,y,m,u⟩
    have r := h.atContact f
    have a := h.nine r
    have e : x (b+2)=false :=
      Bool.eq_false_iff.mpr fun z => u ((a.switch m).2.mpr (.inl z))
    have c := (a.atNine rfl).mp f
    have table : ∀ b d e : Bool, 16≤depth 9 b false false d e →
        b=true ∧ d=true ∧ e=true := by decide +kernel
    have z := a.2
    rw [bound,e,c] at z
    have v := table _ _ _ z
    exact ⟨(triple_iff h.1).mpr r,v.1,e,c,v.2⟩
  rintro ⟨tri,_,e,c,_⟩
  have a := h.nine ((triple_iff h.1).mp tri)
  have m : Matches x (raise x b) b := by
    intro i u
    rw [raise,if_neg (by omega)]
  refine ⟨(a.atNine rfl).mpr c,raise x b,m,?_⟩
  rw [(a.switch m).2,raise,if_pos rfl,e]
  decide

/-- Even a newly prepared station cannot turn the travelling
zero into a causal two-tick release while the fifth site still
lies in the light cone of the empty interval. -/
theorem uncollided (a : Queue.Panel) (j k t i : Nat)
    (c : a.clear k (Ruler.frame x t)=true) (r : 3≤a.distance j)
    (d : 2*i<Copper.depth a j k+2) (u : a.distance j≤a.distance k)
    (align : b+3=a.tap j+↑t-↑i) (h : Primed (run x (t+i)) b p) :
    ¬Causal (run x (t+i)) b := by
  intro z
  have e := (h.characterize.mp z).2.2.2.2.2
  have v := (a.geometry j).2.1
  have w := (a.geometry k).2.1
  unfold Copper.depth at d
  have m : ∀ y, b+5-↑i≤y → y≤b+5+↑i → run x t y=false := by
    intro y lo hi
    have f := ((a.blank ..).mp c).2 (y-↑t) (by omega) (by omega)
    rw [Ruler.frame,Int.sub_add_cancel] at f
    exact f
  have zero : ∀ k y, run (fun _ => false) k y=false := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; simp [run,step,ih,localRule]
  rw [run_add,light_cone (y:=fun _ => false) m,zero] at e
  contradiction

theorem isolated (a : Queue.Panel) (j k t i : Nat)
    (c : a.clear k (Ruler.frame x t)=true) (r : 3≤a.distance j)
    (d : 2*i<Copper.depth a j k) (align : b+3=a.tap j+↑t-↑i)
    (h : Primed (run x (t+i)) b p) (f : First (run x (t+i)) b 2) :
    ∀ y, Matches (run x (t+i)) y b → First y b 2 := by
  intro y same
  have d' : a.distance j≤a.distance k := by unfold Copper.depth at d; omega
  apply Classical.byContradiction
  exact fun n => uncollided a j k t i c r (by omega) d' align h ⟨f,y,same,n⟩

theorem Primed.control (h : Primed x b p) (s : signature x b)
    (y : Row) (m : Matches x y b) :
    First y b 2 ↔ y (b+3)=false := by
  have r := (h.nine ((triple_iff h.1).mp s.1)).switch m
  rw [r.2,s.2.2.1]
  simp

theorem Primed.single (h : Primed x b p) :
    Causal x b ↔ First x b 2 ∧ Quiet (raise x b) b 3 := by
  have m : Matches x (raise x b) b := by
    intro i u
    rw [raise,if_neg (by omega)]
  constructor
  · intro c
    have a := h.nine (h.atContact c.1)
    refine ⟨c.1,?_⟩
    intro i hi
    have q := (a.switch m).1
    by_cases e : i<2
    · exact q i e
    rw [show i=2 by omega]
    intro e
    have z := (h.control (h.characterize.mp c) _ m).mp ⟨e,q⟩
    rw [raise,if_pos rfl] at z
    contradiction
  rintro ⟨f,q⟩
  exact ⟨f,_,m,fun e => q 2 (by decide) e.1⟩

theorem distinction (early : Bool) :
    signature (run (Wake.initial early) 37) 0 ↔ early=false := by
  have w := Wake.prepared early
  have a := (load w.1 (w.2.replace (by decide) (by decide +kernel))).1
  have d := a.wait (t:=37) (fun i h => (Wake.arrival39 early).2 i (by omega))
  rw [←d.characterize]
  cases early with
  | true =>
    refine ⟨?_,fun e => Bool.noConfusion e⟩
    rintro ⟨_,y,m,u⟩
    exact False.elim (u (persists y m))
  | false =>
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    have q : Quiet (Wake.initial false) 0 37 :=
      fun i e => (Wake.arrival39 false).2 i (by omega)
    refine ⟨(from_now q).mp (Wake.arrival39 false),raised false,?_,?_⟩
    · intro i e
      rw [change,if_neg (by omega)]
    intro f
    exact prevent 0 2 (by simpa using f.1)

end Window
end Rule30.Coupler
