import Rule30.CompassTravel
import Rule30.DispatchSupply

/-!
One supply serves every count. Its only deviation on the next
940 sites from the repeating stock is the command bit at site −1.
Earlier cells use the two common boundary traces.
-/
namespace Rule30.Rotor.Front.Pair.Compass
open Ruler
open Dispatch (makeColumn)

def card (v : Bool) (d : Nat) :=
  stock 0 (-1-d) ^^ (v && decide (d=0))

def supply (p : Program) (i j : Nat) : Nat → Bool :=
  match j with
  | 0 => fun t => stock t (-939)
  | 1 => fun t => stock t (-940)
  | d+2 => makeColumn 820
      (if h : d<940 then card (p (i+1)) d
       else supply p (i+1) (d-940+2) 0)
      (supply p i (d+1)) (supply p i d)
termination_by j
decreasing_by all_goals omega

def material (p : Program) (i d : Nat) :=
  if d<940 then card (p i) d else supply p i (d-940+2) 0

theorem supply.target (p : Program) (i d : Nat) :
    supply p i (d+2) 820=material p (i+1) d := by
  rw [supply,Dispatch.makeColumn.end_at,material]
  split <;> simp_all

theorem supply.next (p : Program) (i d : Nat) {t : Nat} (lt : t<820) :
    supply p i (d+2) (t+1)=
      (supply p i (d+2) t ^^ (supply p i (d+1) t || supply p i d t)) := by
  rw [supply]
  exact Dispatch.makeColumn.step _ _ _ _ lt

def Active (p : Program) (i c : Nat) (y : Row) : Prop :=
  Record c y ∧ ∀ d : Nat, y (-1-d)=material p i d

variable {p : Program} {i c : Nat} {y : Row}

theorem Active.command (h : Active p i c y) : y (-1)=!(p i) := by
  have u := h.2 0
  rw [material,if_pos (by decide),card] at u
  cases e : p i <;> rw [e] at u <;> exact u

theorem Active.virtual (h : Active p i c y) (t : Nat) (j : Int) (lo : -940≤j) :
    frame y t j=frame (full (p i) y) t j := by
  apply Ruler.same (a:= -940) _ _ _ lo
  intro k hk
  rw [full]
  split
  · have u := h.2 (-1-k).toNat
    rw [show (-1:Int)-↑(-1-k).toNat=k by omega,material,if_pos (by omega),
      card,show (-1:Int)-↑(-1-k).toNat=k by omega] at u
    by_cases e : k+1=0
    · simpa [e,show (-1-k).toNat=0 by omega] using u
    simpa [e,show (-1-k).toNat≠0 by omega] using u
  rfl

theorem Active.side (h : Active p i c y) (t : Nat) (lt : t<820)
    (j : Nat) (lo : j<2) : frame y t (-939-j)=supply p i j t := by
  have m := gap_nonneg (update (p i) c)
  rw [h.virtual _ _ (by omega),(h.1.run (p i)).2 t lt _ (by omega),Nat.zero_add]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rw [supply] <;> rfl

theorem Active.propagate (h : Active p i c y)
    {t : Nat} (le : t≤820) (d : Nat) :
    frame y t (-941-d)=supply p i (d+2) t := by
  induction t generalizing d with
  | zero =>
    rw [origin,show (-941:Int)-d= -1-↑(940+d:Nat) by omega,
        h.2,material,if_neg (by omega),show 940+d-940=d by omega]
  | succ t ih =>
    have prev (j : Nat) : frame y t (-939-j)=supply p i j t := by
      by_cases lt : j<2
      · exact h.side _ (by omega) j lt
      have v := ih (by omega) (j-2)
      rw [show (-941:Int)-↑(j-2:Nat)= -939-j by omega,Nat.sub_add_cancel (by omega)] at v
      exact v
    rw [add,tick,supply.next _ _ _ (by omega),ih (by omega),
      show (-941:Int)-d+1= -939-↑(d+1:Nat) by omega,
      show (-941:Int)-d+2= -939-d by omega,prev,prev]

def advance (y : Row) := shift (frame y 820) (-940)

theorem Active.next (h : Active p i c y) :
    Active p (i+1) (update (p i) c) (advance y) := by
  let q := update (p i) c
  have l := (h.1.run (p i)).1
  have m := gap_nonneg (update (p i) c)
  have step (j : Int) (lo : 0≤j) :
      advance y j=frame (full (p i) y) 820 (j-940) := by
    rw [advance,shift,show j+ -940=j-940 by omega,h.virtual _ _ (by omega)]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j lo hi
    rw [step _ lo,l.early _ (by omega),stock,stock]
    apply bit.same
    omega
  · intro k hk
    rw [step _ (by omega),show gap q+k-940=gap q-940+k by omega]
    exact l.2.1.1 _ hk
  · obtain ⟨a,lt,e⟩ := l.2.1.2
    refine ⟨a,lt,fun k hk => ?_⟩
    rw [step _ (by omega)]
    have u := e _ hk
    rw [show gap q+↑(form q).span+k-940=gap q-940+↑(form q).span+k by omega]
    exact u
  intro d
  rw [advance,shift,show (-1:Int)-d+ -940= -941-d by omega,
      h.propagate (by decide),supply.target]

end Rule30.Rotor.Front.Pair.Compass
