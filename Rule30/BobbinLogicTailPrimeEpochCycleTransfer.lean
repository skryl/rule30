import Rule30.BobbinLogicTailPrimeEpochCycleProduct

/-!
For the controller immediately east of the next changing higher
digit, that digit flips after every complete lap on every input.
There is a launch phase at which the new digit then controls an
equality write to the next available operand. All three bits at
delivery are independent, with the rest of the initial suffix free.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
open RingScan
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {m k i : Nat}

def undo (g b : Bool) (d : Bool × Bool × Bool) :=
  let u := d.1 ^^ g
  let v := d.2.1 ^^ (u || b)
  (u,v,d.2.2 ^^ (v || u))

theorem restore (g b : Bool) (d : Bool × Bool × Bool) : op g b (undo g b d)=d := by
  rcases d with ⟨u,v,w⟩
  decide +revert +kernel

def put (d : Bool × Bool × Bool) (s : Tape) : Tape
  | 0 => d.1
  | 1 => d.2.1
  | 2 => d.2.2
  | n+3 => s (n+3)

/-- Initializing just three bits suffices for any desired delivery
state. No assumption is made about later or earlier computation. -/
theorem Returns.onto (h : Returns x m (2^(k+1))) (i j : Nat) (s : Tape)
    (d : Bool × Bool × Bool) :
    ∃u : Tape, (∀n≥3, u n=s n) ∧ register x m k i u j=d := by
  induction j generalizing d with
  | zero =>
    refine ⟨put d s,?_,?_⟩
    · intro n l
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [Nat.add_comm];rfl
    · rw [start];rfl
  | succ j ih =>
    obtain ⟨u,l,e⟩ := ih (undo (choose x m (i+j)) (b x m (i+j)) d)
    exact ⟨u,l,by rw [h.run,command,e,restore]⟩

theorem Returns.digit (h : Returns x m (2^(k+1))) (i : Nat) (s : Tape) (j : Nat) :
    ((register x m k i s j).1 ^^ a x m (i+j))=(s 0 ^^ a x m i) := by
  induction j with
  | zero => rw [start,Nat.add_zero i]
  | succ j ih =>
    rw [h.run,command,op,choose,request,←Nat.add_assoc]
    exact (show ∀u v w : Bool,((u ^^ (v ^^ w)) ^^ w)=(u ^^ v) by decide) _ _ _
      |>.trans ih

theorem carry (h : Drive x m 1 (k+1)) (i : Nat) (s : Tape) :
    Anti (fun j => (register x m k i s j).1) (k+1) := by
  intro j
  have e := ((controls h).digit i s (j+2^(k+1))).trans ((controls h).digit i s j).symm
  rw [←Nat.add_assoc] at e
  exact (show ∀u v w z : Bool,(u ^^ w)=(v ^^ z) → w≠z → u≠v by decide) _ _ _ _ e
    (changing h _)

theorem active (h : Drive x m 1 (k+1)) :
    ∃i<2^(k+1), choose x m i=true := by
  obtain ⟨i,l,a⟩ := (changing h).switch
  change choose x m i≠choose x m (i+2^k) at a
  rw [Nat.pow_succ]
  cases e : choose x m i with
  | true => exact ⟨i,by omega,e⟩
  | false =>
    refine ⟨i+2^k,by omega,?_⟩
    exact (show ∀a b : Bool,a≠b → a=false → b=true by decide) _ _ a e

theorem nextLap (h : Drive x m 1 (k+1))
    (s : Tape) (j : Nat) (l : choose x m (i+j)=true) :
    let d := register x m k i s
    let t := j+2^(k+1)
    (d t).1=(!(d j).1) ∧
      (d (t+2)).2.2=((d t).2.2 ^^ ((d t).1==(d t).2.1)) := by
  dsimp only
  refine ⟨(show ∀u v : Bool, u≠v → u=(!v) by decide) _ _ (carry h i s j),?_⟩
  have f : choose x m (i+j+2^(k+1))=true := ((changing h).repeats (i+j)).trans l
  have a := (controls h).update i s (j+2^(k+1))
  dsimp only at a
  rwa [←Nat.add_assoc i j,f,Bool.and_true] at a

/-- A complete cycle produces a fresh opposite digit, then uses
that output to write the operand. X and Y can be set arbitrarily
at the handoff by choosing their initial values. -/
theorem transfer (h : Drive x m 1 (k+1)) :
    ∃i<2^(k+1), ∀a b c : Bool, ∀s : Tape, ∃u : Tape,
    let d := register x m k i u
    let n := 2^(k+1)
    (∀j≥3, u j=s j) ∧ u 0=a ∧ d n=(!a,b,c) ∧
      (d (n+2)).2.2=(c ^^ ((!a)==b)) := by
  obtain ⟨i,l,q⟩ := active h
  refine ⟨i,l,fun a b c s => ?_⟩
  obtain ⟨u,v,e⟩ := (controls h).onto i (2^(k+1)) s (!a,b,c)
  have z := nextLap (i:=i) h u 0 q
  dsimp only at z
  rw [Nat.zero_add,e,start] at z
  exact ⟨u,v,(show ∀a b : Bool,(!a)=(!b) → b=a by decide) _ _ z.1,e,z.2⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
