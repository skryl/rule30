import Rule30.TrackEchoWord

namespace Rule30.TrackEcho
open DoubleRelay.Bobbin.Track hiding kind Kind
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.B75
open ForwardLoom.B75.Diagonal (scan stutter mode)
open TrackChime.Trio (State)
open TrackChime.Beat (Kind kind)
open TrackChime (next value adjust)
open TrackTriplet (stream arrival)
set_option Elab.async false

variable {P w : Word} {i j k d a b c n m : Nat} {H : Prop}
variable {u v : Nat → Bool} {p q : Nat → Nat}

def phase (i : Nat) := Diagonal.date 0 i%35
def state (u : Nat → Bool) (i : Nat) := scan stutter u 0 i

theorem tags (i : Nat) :
    (mode 0 i=1 ↔ phase i=26) ∧ (mode 0 i=3 ↔ phase i=23) := by
  have h : ∀r : Fin 35,(kind r.val=1 ↔ r.val=26) ∧ (kind r.val=3 ↔ r.val=23) :=
    by decide +kernel
  simpa only [phase,mode,kind,Nat.mod_mod] using h ⟨Diagonal.date 0 i%35,by omega⟩

theorem advance (u : Nat → Bool) (n : Nat) :
    state u (n+1)=stutter.next (mode 0 n) (state u n) (u n) := rfl

theorem clear.more (h : clear u p a n) (z : u n=true → p n=26 ∨ p n=23) :
    clear u p a (n+1) := by
  intro i l r q
  by_cases b : i=n
  · subst i;exact z q
  exact h i l (by omega) q

theorem first.more (h : first u p n) (z : u n=true → p n=26 ∨ p n=23) :
    first u p (n+1) := by
  obtain ⟨a,l,t,c⟩ := h
  exact ⟨a,by omega,t,c.more z⟩

theorem second.more (h : second u p n) (z : u n=true → p n=26 ∨ p n=23) :
    second u p (n+1) := by
  obtain ⟨a,b,l,m,t,e,c⟩ := h
  exact ⟨a,b,l,by omega,t,e,c.more z⟩

private theorem rules (h : Kind) (s : State) (t : Bool) :
    (stutter.next h s t=1 → (t=false ∧ s=1) ∨ (t=true ∧ h=1)) ∧
    (stutter.next h s t=2 → (t=false ∧ s=2) ∨ (t=true ∧ h=3 ∧ (s=1 ∨ s=2))) ∧
    (stutter.next h s t=3 → s=3 ∨ (t=true ∧ h=1 ∧ s=2)) := by
  cases t <;> decide +revert +kernel

theorem sound (u : Nat → Bool) (n : Nat) :
    (state u n=1 → first u phase n) ∧
    (state u n=2 → second u phase n) ∧
    (state u n=3 → matchWord u phase) := by
  induction n with
  | zero => change ((0:State)=1 → _) ∧ ((0:State)=2 → _) ∧ ((0:State)=3 → _);simp
  | succ n ih =>
    rw [advance]
    obtain ⟨r,s,t⟩ := rules (mode 0 n) (state u n) (u n)
    obtain ⟨h,g⟩ := tags n
    refine ⟨fun z=>?_,fun z=>?_,fun z=>?_⟩
    · rcases r z with ⟨a,b⟩|⟨a,b⟩
      · exact (ih.1 b).more (by simp [a])
      exact ⟨n,by omega,⟨a,h.mp b⟩,fun i l w => by omega⟩
    · rcases s z with ⟨a,b⟩|⟨a,b,c|c⟩
      · exact (ih.2.1 b).more (by simp [a])
      · obtain ⟨i,l,q,y⟩ := ih.1 c
        exact ⟨i,n,l,by omega,q,⟨a,g.mp b⟩,y.more (fun _ => .inr (g.mp b))⟩
      exact (ih.2.1 c).more (fun _ => .inr (g.mp b))
    rcases t z with a|⟨a,b,c⟩
    · exact ih.2.2 a
    exact ⟨n,ih.2.1 c,a,h.mp b⟩

end Rule30.TrackEcho
