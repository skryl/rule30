import Rule30.CopperQuartzSource

/-! The moving binary execution is productive on every input, even when the original source empties unmarked. The flagged branch consumes a pure growing train. -/
namespace Rule30.Copper.Quartz
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
local notation "a₀" => target p
local notation "w₀" => seed p w
theorem launch (q : Target) (v : Word) (n : Nat)
    (h : ∀ i<n, (state q.prog v i).tape≠[] ∧ ¬q.marked (state q.prog v i)) :
    ∃ z, state q.prog v n=Seal.state q n z ∧ Prism.stream q v n=plain z := by
  induction n with
  | zero => exact ⟨v,Seal.begin q v,rfl⟩
  | succ n ih =>
    obtain ⟨z,a,b⟩ := ih (fun i l => h i (by omega))
    have r := h n (Nat.lt_succ_self _)
    rw [a] at r
    cases z with
    | nil => exact False.elim (r.1 rfl)
    | cons c z =>
      refine ⟨z++Bell.emit q n c,by rw [successor,a,Seal.consume],?_⟩
      rw [Prism.stream,b,show plain (c::z)=some c::plain z from rfl,
        Prism.pop,Siren.write,Siren.safe r.2]
      simp only [plain,List.map_append]

theorem before {n : Nat} (e : Drain.Final p w n) (j : Nat) (l : j≤n) :
    Stream p w j=plain (Drain.trace p w j).tape := by
  have h := first p w e
  obtain ⟨u,a,b⟩ := launch (target p) (seed p w) j (fun i v =>
    ⟨(e.earlier i (by omega)).1,h.2 i (by omega)⟩)
  exact b.trans (congrArg (fun c => plain c.tape) a.symm)

theorem negative (h : ¬Yes p w) (j : Nat) :
    Stream p w j=plain (Drain.trace p w j).tape ∧ Stream p w j≠[] := by
  have f (i : Nat) : (Drain.trace p w i).tape≠[] :=
    fun e => h ((Drain.exhaustion p w).mpr ⟨i,e⟩)
  have g : ¬Prism.Yes (target p) (seed p w) := mt (exactTarget p w).mp h
  obtain ⟨u,a,b⟩ := launch (target p) (seed p w) j (fun i _ => ⟨f i,fun e => g ⟨i,e⟩⟩)
  have t : Stream p w j=plain (Drain.trace p w j).tape :=
    b.trans (congrArg (fun c => plain c.tape) a.symm)
  exact ⟨t,by rw [t];simp [plain,f]⟩

theorem growth {n : Nat} (e : Drain.Final p w n) (k : Nat) :
    Stream p w (n+1+k)=train (k+1) := by
  induction k with
  | zero => exact alone p w e
  | succ k ih =>
    have r : Stream p w (n+1+k+1)=Prism.pop (target p) (n+1+k) (Stream p w (n+1+k)) := rfl
    rw [←Nat.add_assoc,r,ih,Siren.more,Prism.pop,Siren.write,Siren.rear,Siren.rear,
      List.append_assoc];rfl

theorem running (j : Nat) : Stream p w j≠[] := by
  by_cases h : Yes p w
  · obtain ⟨n,_,e⟩ := Drain.terminal p w h
    rcases Nat.lt_trichotomy j n with l|rfl|l
    · rw [before p w e j (by omega),plain]
      exact mt List.map_eq_nil_iff.mp (e.earlier j l).1
    · rw [before p w e j (Nat.le_refl _)]
      change plain (Drain.Machine.path (Drain.initial p w) j).tape≠[]
      rw [e.final];exact List.cons_ne_nil _ _
    rw [show j=n+1+(j-(n+1)) by omega,growth p w e,Siren.more]
    exact List.cons_ne_nil _ _
  exact (negative p w h j).2

theorem forever (i : Nat) : live (Prism.program (target p)) (Prism.input (seed p w)) i := by
  have h : (Prism.current (target p) (seed p w) (8*i)).tape≠[] := by
    have a := (Prism.tracks (target p) (seed p w) i).2
    unfold Prism.row at a
    apply mt (congrArg List.length)
    rw [a,Prism.size,List.length_nil]
    have z : (Stream p w i).length≠0 := mt List.length_eq_zero_iff.mp (running p w i)
    change 8*(Stream p w i).length≠0;omega
  exact fun j l => Prism.prefixLive _ _ _ h j (by omega)

end Rule30.Copper.Quartz
