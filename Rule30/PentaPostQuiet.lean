import Rule30.PentaPostRule
import Rule30.PentaPostPulse

/-! Requiring quiet until all literal payload bits have crossed
rules out every later firing on sufficiently long raw inputs.
This applies to every table and to the Pulse calendar on unrestricted
raw words. The subset of valid compiled two-counter programs is
not assumed to contain arbitrary payloads. -/
namespace Rule30.Penta.Post.Literal
set_option Elab.async false
open HiddenTile.Ivy.Fifo (line tick takeOne)
variable {c : CTS.Program} {m n : Nat} {w : List Bool}

theorem Bell.quiet (b : Bell m) (u : m≤n)
    (h : ∀x:List Bool,x.length=n → ∀d<start c n+m,
      b.event (trace (seed c x)) d=false) (len : w.length=n) : ¬b.sounds c w := by
  intro y
  obtain ⟨z,s,d,t,f⟩ := b.cylinder y (by omega)
  let v := List.replicate (n-m) false
  have p : v.length+m=n := by simp [v];omega
  have g := f v (by omega)
  rw [h _ (by rw [List.length_append];omega) _ (by rw [len] at t;exact t)] at g
  contradiction

theorem all_high (p : CTS.Program) (n i : Nat) (h : i<n) :
    (line p (List.replicate n true) i).head?=some true := by
  have extend (k : Nat) (u : k≤n) : ∃z,
      line p (List.replicate n true) k=List.replicate (n-k) true++z := by
    induction k with
    | zero => exact ⟨[],by rw [List.append_nil];rfl⟩
    | succ k ih =>
      obtain ⟨z,f⟩ := ih (by omega)
      rw [tick,f,show n-k=n-(k+1)+1 by omega,List.replicate_succ,List.cons_append,takeOne,
        if_pos rfl,List.append_assoc]
      exact ⟨_,rfl⟩
  obtain ⟨z,f⟩ := extend i (by omega)
  rw [f,show n-i=n-(i+1)+1 by omega,List.replicate_succ,List.cons_append]
  rfl

theorem calendar (c p : CTS.Program) (clock : Nat → Nat) (a : ∀i,i≤clock i)
    (b : Bell m) (l : m≤n) (r : clock 0<n) :
    ¬∀x:List Bool,x.length=n → ∀d,b.event (trace (seed c x)) d=
      fire c p clock (trace (seed c x)) d := by
  intro h
  have q (x : List Bool) (s : x.length=n) (d : Nat) (u : d<start c n+m) :
      b.event (trace (seed c x)) d=false := by
    rw [h _ s]
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨j,e,_⟩ := (Post.event _ _ _ _ a _).mp g
    have v := late c x (3*clock j+1)
    rw [←offset_eq,s] at v
    unfold appointment at e
    unfold start at u
    unfold offset at v
    omega
  let w := List.replicate n true
  have sz : w.length=n := List.length_replicate
  apply b.quiet l q sz
  refine ⟨appointment c w (clock 0),?_⟩
  rw [h _ sz,Post.event c p w clock a]
  exact ⟨0,rfl,(Observer.actualHead ..).mpr (all_high p n _ r)⟩

theorem pulse_calendar (b : Bell m) (l : m≤n) (r : Pulse.tick 0<n) :
    ¬∀x:List Bool,x.length=n → ∀d,b.event (trace (seed Pulse.source x)) d=
      alarm (trace (seed Pulse.source x)) d :=
  calendar _ _ _ Pulse.tick_bound b l r

end Rule30.Penta.Post.Literal
