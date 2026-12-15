import Rule30.CompassBellCrestTempoFieldCarryClaveRelay

/-! Exact onset in a diagnostic run. Either tap can suppress a true candidate. Canceling any number of candidates keeps the same physical row active for the next one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


variable {w : Word} {t k j i : Nat} {d : Edits}

theorem clear (z : d 0=(false,false)) (p : ∀i,i<j → ¬loss (diagnostic w d) (answer i)) :
    free w d j := by
  induction j with
  | zero => intro _ a;omega
  | succ j ih =>
    have a := ih (fun _ l => p _ (by omega))
    intro i l
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with rfl|g
    · by_cases e : i=0
      · simp [e,updated,z,symbol]
      cases b : updated w d i
      · rfl
      exact False.elim (p _ (by omega) ((signal a (by omega)).mpr b))
    exact a _ g

theorem diagnostics (z : d 0=(false,false)) (w : Word) (t : Nat) :
    onset (diagnostic w d) t ↔ ∃j,t=answer j ∧ free w d j ∧ updated w d j=true := by
  constructor
  · rintro ⟨v,p⟩
    let i := (t+1)/14
    have a : free w d i := clear z fun _ l => p _ (by unfold answer tick i at *;omega)
    have c : t=answer i := by
      have q : answer i≤t := Nat.le_of_not_gt (fun l => quiet a l v)
      unfold answer tick i at *;omega
    have l : 0<i := by have := v.1;unfold answer tick at c;omega
    exact ⟨_,c,a,(signal a l).mp (c ▸ v)⟩
  rintro ⟨i,rfl,h,q⟩
  by_cases e : i=0
  · simp [e,updated,z,symbol] at q
  exact ⟨(signal h (by omega)).mpr q,fun _ l => quiet h l⟩

theorem silent (h : ∀i,updated w d i=false) (t : Nat) : ¬loss (diagnostic w d) t :=
  quiet (j:=t) (fun i _ => h i) (by unfold answer tick;omega)

def single (j : Nat) (e f : Bool) : Edits := fun i => if i=j then (e,f) else (false,false)

theorem priorSingle (h : Earlier w j) (e f : Bool) : free w (single j e f) j := by
  intro i l
  simp [updated,single,h _ l,show i≠j by omega]

theorem flip (h : Earlier w j) (l : 0<j) (e f : Bool) :
    let r := diagnostic w (single j e f)
    (!r (tick j) 0)=symbol w j ∧ r (tick j+1) 1=(symbol w j ^^ e) ∧
    (onset r (answer j) ↔ ((symbol w j ^^ e) ^^ f)=true) := by
  dsimp only
  have a := priorSingle h e f
  obtain ⟨u,v⟩ := taps a
  refine ⟨u,by simpa [single] using v,?_⟩
  rw [onset,signal a l,and_iff_left (fun _ q => quiet a q)]
  simp [updated,single]

theorem canceled (h : First w j) {e f : Bool} (c : e≠f) :
    updated w (single j e f) j=false := by
  simp [updated,single,h.2]
  cases e <;> cases f <;> simp_all

theorem lone (h : First w j) (p : ∀i,j<i → symbol w i=false)
    {e f : Bool} (c : e≠f) (t : Nat) : ¬loss (diagnostic w (single j e f)) t := by
  apply silent
  intro i
  by_cases b : i=j
  · subst i;exact canceled h c
  rcases Nat.lt_or_gt_of_ne b with l|l
  · exact priorSingle h.1 e f _ l
  simp [updated,single,b,p _ l]

theorem resumed (h : First w j) (q : j<k) (p : symbol w k=true)
    (l : ∀i,j<i → i<k → symbol w i=false) {e f : Bool} (c : e≠f) :
    onset (diagnostic w (single j e f)) (answer k) := by
  have a : 0<j := by
    have := h.2
    apply Nat.lt_of_not_ge; intro b
    rw [show j=0 by omega] at this;contradiction
  apply (diagnostics (by simp [single,show 0≠j by omega]) _ _).mpr
  refine ⟨k,rfl,?_,by simp [updated,single,show k≠j by omega,p]⟩
  intro i r
  by_cases b : i=j
  · subst i;exact canceled h c
  rcases Nat.lt_or_gt_of_ne b with g|g
  · exact priorSingle h.1 e f _ g
  simp [updated,single,b,l i g r]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
