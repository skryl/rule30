import Rule30.BobbinLogicEnergyOwner

/-! A single correction at depth n+1 adjusts one outgoing shift at
each parent of length n. Its actions through n+1 remain the identity.
All other siblings at the next level can be left unspecified. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (act below)
open Branch (Same Match sec jump weight)
set_option Elab.async false

theorem childZero {v : Tape} {n : Nat} (h : Same (n+1) v []) (a : Match v []) :
    ∀p : Tape,p.length=n → Match (below v p) [] := by
  induction n generalizing v with
  | zero => exact fun p l => by rw [List.eq_nil_of_length_eq_zero l];exact a
  | succ n ih =>
    intro p l
    match p with
    | [] => contradiction
    | i::p =>
      have g : Same (n+1) (sec v i) [] := h.atChild i
      have e (j : Digit) : jump (sec v j)=0 := (h.atChild j).jumpEq
      have q : weight (sec v i)=0 := by rw [Branch.law,a.2,e,e];rfl
      exact ih g ⟨e i,q⟩ p (Nat.succ.inj l)

def Delta (n : Nat) (pick value : Tape → Digit) : Branch.Table :=
  fun p j => if p.length=n then adjust (pick p) (value p) j else 0

theorem simultaneous (n : Nat) (pick value : Tape → Digit) :
    ∃w,Same (n+1) w [] ∧ ∀p : Tape,p.length=n →
      jump (below w (p++[pick p]))=value p := by
  obtain ⟨w,d,m,r⟩ := Branch.table (n+1) 0 0 (Delta n pick value)
  have a : Match w [] := ⟨d,m⟩
  have h : Same (n+1) w [] := by
    apply Branch.determine n a
    intro p l j ne
    have z : Branch.labels [] p j=0 := by
      rw [Branch.labels,(Drift.Sends.empty _).2];rfl
    rw [r _ (by omega) _ ne,Delta,if_neg (Nat.ne_of_lt l),z]
  refine ⟨w,h,?_⟩
  intro p l
  let u := below w p
  have g : Branch.shifts (sec u)=adjust (pick p) (value p) := by
    apply Branch.forceLast
    · rw [Branch.total,zeroTotal]
      exact (childZero h a p l).2
    intro i ne
    have t := r p (by omega) i ne
    rw [Delta,if_pos l,Action.below.append] at t
    exact t
  rw [Action.below.append]
  change Branch.shifts (sec u) (pick p)=_
  rw [g,adjust,if_pos rfl]

theorem adjustAll (n : Nat) (v : Tape) (pick value : Tape → Digit) :
    ∃z,Same (n+1) z v ∧ ∀p : Tape,p.length=n →
      jump (below z (p++[pick p]))=value p := by
  let need (p : Tape) := value p - jump (below v (p++[pick p]))
  obtain ⟨u,a,e⟩ := simultaneous n pick need
  refine ⟨u++v,?_,?_⟩
  · intro s l
    rw [Action.append,a _ l,Action.none]
  intro p l
  rw [Action.below.product,a _ (by simp [l]),Action.none,Branch.joinJump,e _ l]
  exact (show ∀x y : Digit,x-y+y=x by decide) _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
