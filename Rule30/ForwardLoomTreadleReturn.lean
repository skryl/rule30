import Rule30.ForwardLoomTreadleAlternating

/-! After four raw commands the station enters its active cycle.
At every second return from then on, the very same physical bit
is available as an intervention on the oldest generated answer. -/
namespace Rule30.ForwardLoom.Treadle
open Rule30.Packet (Has)
open HiddenTile.Holly.Home.Nine

theorem tails (f g : Feed) (n : Nat) (h : ∀k,f (n+k)=g k) :
    supply f n=supply g 0 := by
  have a (m k : Nat) : build f (n+k) m=build g k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [build,build,h,show n+k+1=n+(k+1) by omega,ih]
  funext j
  rw [supply,supply,←a _ 0]
  rfl

theorem warm : supply (feed 4 alt) 116=supply (feed 0 alt) 0 := by
  apply tails
  intro k
  rw [feed,feed,show (116+k)/29=k/29+4 by omega,
    show (116+k)%29=k%29 by omega,script,script,plusFour,enable,enable,
    decide_eq_true (by omega),decide_eq_true (by omega)]

theorem turnBack : supply (feed 0 alt) 58=supply (feed 0 alt) 0 :=
  (repeats 0 (n:=0) (p:=2) (by decide) fun i _ => plusTwo i).same

def Contact (x : Row) := Primed x ∧ Has x 0 10 643
def visit (n : Nat) := 1425292+712646*n

variable {x : Row}

theorem Cold.first (g : Cold x) : Contact (run x 1425292) := by
  have z := arrive empty alt 4 4
  rw [show history empty alt 4=good by rfl,initialStates.1] at z
  change state (feed 4 alt) 0 (station empty) (115+1)=0 at z
  have h := Aligned.after g (115+1)
  rw [z,Aligned,Nat.zero_add,show 115+1=116 by rfl,warm] at h
  refine ⟨?_,fromZero g 115 (by rfl) z⟩
  unfold Primed Ready
  rw [initialStates.1]
  exact h

theorem Primed.next (g : Primed x) : Contact (run x 712646) := by
  have z := arrive good alt 0 2
  rw [regular 1,initialStates.1] at z
  change state (feed 0 alt) 0 (station good) (57+1)=0 at z
  have h := Aligned.after g (57+1)
  rw [z,Aligned,Nat.zero_add,show 57+1=58 by rfl,turnBack] at h
  refine ⟨?_,fromZero g 57 (by rfl) z⟩
  unfold Primed Ready
  rw [initialStates.1]
  exact h

theorem Cold.contact (g : Cold x) (n : Nat) : Contact (run x (visit n)) := by
  induction n with
  | zero => exact g.first
  | succ n ih =>
    rw [show visit (n+1)=visit n+712646 by unfold visit;omega,run_add]
    exact Primed.next ih.1

theorem Contact.change (g : Contact x) : Changed (lower x) := by
  obtain ⟨a,b⟩ := g
  unfold Primed Ready at a
  rw [initialStates.1] at a
  unfold Changed Ready
  rw [initialStates.2]
  exact repin a b

theorem Contact.edited (g : Contact x) :
    x 7=true ∧ lower x 7=false ∧ ∀j,j≠7 → lower x j=x j := by
  refine ⟨(g.2 7 (by decide)).symm,rfl,fun j l => ?_⟩
  rw [lower,Carousel.set,if_neg l]

theorem Primed.period (g : Primed x) (t : Nat) :
    run x (712646+t) sensor=run x t sensor := by
  rw [run_add]
  exact Aligned.trace g.next.1 g t fun _ _ => Iff.rfl

end Rule30.ForwardLoom.Treadle
