import Rule30.TrackRideBridge

/-! The unbounded prefix can be interrupted at any one of its
surviving X or Y commands. The edited run loses the register bit
for good on a live input, and loses the report on a halting input. -/
namespace Rule30.TrackRide
open TrackBrake (clock view digit Holds iterate)
open RightMemory (Ready)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def first (b : Bool) := if b then 0xfc5e3ce26 else 0x1f178f3898
def second (b : Bool) := if b then 0x885e3ce26 else 0x2178f3898
def Missing (b : Bool) (u : Nat) :=
  u=scar b false (pin b) ∨ u=scar b true (pin b) ∨ u=first b ∨ u=second b

variable {x : Row} {d k u : Nat} {b : Bool}

theorem Missing.next (h : Missing b u) : Missing b (iterate u 84 % 2^37) := by
  rcases h with rfl|rfl|rfl|rfl <;> cases b <;> unfold Missing <;> decide +kernel

theorem Missing.after (h : Missing b u) (n : Nat) :
    ∃v : Nat,Missing b v ∧ Holds (view (digit u) (84*n)) 37 v := by
  induction n with
  | zero => exact ⟨u,h,fun _ _ => by rw [Nat.mul_zero,TrackBrake.start]⟩
  | succ n ih =>
    obtain ⟨v,a,r⟩ := ih
    rw [Nat.mul_succ,TrackBrake.again]
    exact ⟨_,a.next,r.after 84⟩

theorem Missing.contact (h : Missing b u) :
    u.testBit (pin b)=false ∧
    (∀i : Fin 4,(iterate (join u) 11).testBit (38+i.val)=(13:Nat).testBit i.val) ∧
    (∀t : Fin 17,¬∀i : Fin 25,
      (iterate (join u) t.val).testBit (16+i.val+t.val)=mark.testBit i.val) := by
  rcases h with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem Missing.silent (h : Missing b u) (w : front x 0=stock) (f : Field x (-29) 0 77 (join u)) :
    Ready (run x 11) (-3) false ∧ ∀t : Nat,¬alarm.fires (run x t) := by
  have a : Ready (run x 11) (-3) false := by
    apply RightMemory.ready.mpr
    refine ⟨supplied w,?_⟩
    unfold RightMemory.Window
    simp only [Bool.false_eq_true,if_false]
    right;right
    apply word_of _ _ _ (by decide)
    intro i
    rw [(f.advance 11).at_site (38+i.val) _ (by omega) (by omega) (by omega)]
    exact h.contact.2.1 i
  refine ⟨a,?_⟩
  intro t z
  by_cases q : t<17
  · apply h.contact.2.2 ⟨t,q⟩
    intro i
    dsimp only
    rw [←(f.advance t).at_site (16+i.val+t) (-13+↑i.val) (by omega) (by omega) (by omega)]
    exact fires.mp z i
  obtain ⟨r,rfl⟩ : ∃r,t=11+r := ⟨t-11,by omega⟩
  rw [run_add] at z
  have q' := appointment a r z
  omega

theorem Line.silence (h : Line x d b) (l : k≤2*d+4) :
    let y := cut x d k (pin b)
    Ready (run y (pivot d-clock k)) (-3) false ∧ ∀t : Nat,¬alarm.fires (run y t) := by
  have g : Missing b (scar b (TrackBrake.phase k) (pin b)) := by
    cases TrackBrake.phase k
    · exact Or.inl rfl
    exact Or.inr (Or.inl rfl)
  obtain ⟨_,m,e⟩ := g.after (2*d+4-k)
  obtain ⟨a,v⟩ := m.silent (h.common l _) (h.merge l _ _ e)
  have u : clock k≤prepare d := by unfold clock prepare;omega
  dsimp only [residual] at a v
  rw [←run_add,show prepare d-clock k+11=pivot d-clock k by rw [duration];omega] at a
  refine ⟨a,?_⟩
  intro t
  by_cases q : clock k+t<prepare d
  · exact h.before_cut k _ _ q
  obtain ⟨r,rfl⟩ : ∃r,t=prepare d-clock k+r := ⟨t-(prepare d-clock k),by omega⟩
  rw [run_add]
  exact v r

theorem Line.forever (h : Line x d true) (l : k≤2*d+4) (n : Nat) :
    run x (pivot d+(10*n+2)) (-3+↑n+1)=true ∧
    run (cut x d k 0) (pivot d-clock k+(10*n+2)) (-3+↑n+1)=false := by
  rw [run_add x (pivot d),run_add (cut x d k 0) (pivot d-clock k)]
  exact ⟨h.ready.sample n,(h.silence l).1.sample n⟩

end Rule30.TrackRide
