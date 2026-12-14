import Rule30.TwinExit

/-! The same finite input both runs the fold and activates unbounded periods. -/
namespace Rule30.Twin
open RingScan RingScan.Carry

theorem normal_track (p : Program) (n : Nat) (v : Bool) :
    track (seed p n v) (width n)=ready (fold p v n) := by
  have a : one p (normal p) n v=scan (seed p n v) :=
    natural₁ _ (fun _ h => (report p (normal p) v h).xorB)
      (fun _ h => (report p (normal p) v h).operand)
  have b : two p (normal p) n v=scan (one p (normal p) n v) := by
    refine natural₂ _ (fun _ h => (report p (normal p) v h).equalB) ?_
    intro k h
    rw [(report p (normal p) v h).branch]
    simp [normal]
  have z := entering p (normal p) v n n (by omega)
  rw [normal_carry,current,b,a] at z
  exact z

theorem boot_track (h e s : Tape) (n : Nat) (v : Bool) :
    track (boot h e s n v) (width n)=ready (runBit h e s v n) := by
  let p := gates s
  let t := early p h e
  have z := entering p t v n n (by omega)
  have q : state (seed p n v) (index n)=hot := congrArg Triple.x z
  have a : scan (boot h e s n v)=one p t n v := recover _
  have b : two p t n v=scan (one p t n v) :=
    natural₂ _ (fun _ u => (report p t v u).equalB) (fun _ u => (report p t v u).branch)
  have f : state (boot h e s n v) (index n)=hot := by
    have u : scan (seed p n v) (index n-1)=true := by
      rw [scan,show index n-1+1=index n by unfold index;omega,q];rfl
    have r : one p t n v (index n-1)=true := by
      rw [fixed,u]
      intro k hk
      unfold index
      omega
    rw [← a,scan,show index n-1+1=index n by unfold index;omega] at r
    cases y : state (boot h e s n v) (index n) <;> rw [y] at r <;> first | rfl | contradiction
  have c : carry p t v n=runBit h e s v n :=
    (early_carry p h e v n).trans (executed h e s v n)
  rw [current,c,b,q] at z
  rw [track,width,a,f]
  exact z

variable {x : Tape} {b : Nat} {v : Bool}

theorem quiet_two (h : track x b=ready v) :
    ∀ i≥b+8,passes (trailer x b) 2 i=false := by
  have a := (recorded h 8).trans (endCheck v cold).1
  have q := constant _ _ false (quiet x b) (congrArg Triple.x a)
  exact constant _ _ false q (congrArg Triple.y a)

def machine (h : track x b=ready v) : Setup where
  input := trailer x b
  start := if v then 2 else 3
  src := {
    body := passes (trailer x b) (if v then 2 else 3)
    cut := b+8
    quiet := by
      cases v
      · exact released h
      exact quiet_two h
    live := by
      cases v
      · exact delayed h
      exact released h }
  init := rfl

theorem physical_tail (h : track x b=ready v) (r i : Nat)
    (lo : b+8≤i) (hi : i<capacity (b+8) (3+r)) :
    steps (atTime (trailer x b) (time (b+8) (3+r))) r i=v := by
  have e : steps (atTime (trailer x b) (time (b+8) (3+r))) r i=
      steps (passes (trailer x b) (3+r)) r i :=
    local_steps _ _ (fun _ _ _ => readout _ _ _ _ (by omega))
  rw [e,passes_add,cancel]
  exact released h i lo

theorem old_ticks (x : Tape) (b t i : Nat) (a : i<b) :
    atTime (trailer x b) t i=atTime x t i := by
  rw [run_eq,run_eq]
  exact local_steps _ _ (fun _ _ _ => if_pos (by omega))

end Rule30.Twin
