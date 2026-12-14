import Rule30.TwinRelayWalk

/-!
Two packet formats. Both work at any cut with the same three incoming
states. The first has two literal inputs and an optional inversion.
The second uses operand, reset and sign fields.
-/
namespace Rule30.Twin.Loop
open RingScan RingScan.Carry

inductive Instruction where
  | pair (p : Op)
  | gate (h e s : Bool)
  deriving DecidableEq, Repr

namespace Instruction

def bits : Instruction → Tape
  | pair p => code p
  | gate h e s => image h e s

def act : Instruction → Bool → Bool
  | pair p => advance p
  | gate h e s => fun v => ((v ^^ h) && !e) ^^ s

def reference : Instruction → Bool → Tape
  | pair p => seed (fun _ => p) 1
  | gate h e s => boot (fun _ => h) (fun _ => e) (fun _ => s) 1

theorem cells (c : Instruction) (v : Bool) (i : Nat) (hi : i<42) :
    c.reference v (7+i)=c.bits i := by
  cases c with
  | pair p => exact raw_cell (fun _ => p) v (show 0<1 by decide) hi
  | gate h e s => exact raw_word (fun _ => h) (fun _ => e) (fun _ => s) v (show 0<1 by decide) hi

theorem starts (c : Instruction) (v : Bool) : track (c.reference v) 7=ready v := by
  have a : track (seed (fun _ => ⟨false,false,false⟩) 0 v) 7=ready v :=
    normal_track _ 0 v
  suffices track (c.reference v) (0+7)=
      track (seed (fun _ => ⟨false,false,false⟩) 0 v) (0+7) from this.trans a
  apply first_block (x:=c.reference v) (y:=seed (fun _ => ⟨false,false,false⟩) 0 v) (i:=0) (j:=0) rfl
  intro r h
  rw [Nat.zero_add,seed,if_pos h]
  cases c with
  | pair p => exact if_pos h
  | gate f e s => exact head (fun _ => f) (fun _ => e) (fun _ => s) v h 1

theorem ends (c : Instruction) (v : Bool) : track (c.reference v) (7+42)=ready (c.act v) := by
  cases c with
  | pair p => exact normal_track (fun _ => p) 1 v
  | gate h e s => exact boot_track (fun _ => h) (fun _ => e) (fun _ => s) 1 v

theorem high (c : Instruction) (v : Bool) :
    passes (c.reference v) 3 (7+41)=c.act v := by
  rw [last_bit,show 7+41+1=7+42 by rfl,ends,visible]

def live (c : Instruction) (v : Bool) : Bool :=
  match c with
  | pair p => v ^^ p.diff
  | gate h _ _ => v ^^ h

theorem reused (c : Instruction) (v : Bool) :
    passes (c.reference v) 3 (7+7)=c.live v := by
  cases c with
  | pair p =>
    let f : Program := fun _ => p
    have a := thirdB f v (normal f) (show 0<1 by decide)
    rw [sample₃ _ _ _ (site (show 0<1 by decide) (by decide))] at a
    have u : one f (normal f) 1 v=scan (seed f 1 v) :=
      natural₁ _ (fun _ h => (report f (normal f) v h).xorB)
        (fun _ h => (report f (normal f) v h).operand)
    have b : two f (normal f) 1 v=scan (one f (normal f) 1 v) := by
      refine natural₂ _ (fun _ h => (report f (normal f) v h).equalB) ?_
      intro k h
      rw [(report f (normal f) v h).branch]
      simp [normal]
    rw [b,u] at a
    refine a.trans ?_
    change ((!p.diff) ^^ !v)=(v ^^ p.diff)
    cases p.diff <;> cases v <;> rfl
  | gate h e s =>
    have a := (unedited (fun _ => h) (fun _ => e) (fun _ => s) v
      (show 0<1 by decide)).2.2.2.2.2.2.1
    rw [date₃,observe _ _ _ _ (by unfold width index;omega)
      (by unfold width index;omega)] at a
    exact a

end Instruction

variable {x : Tape} {v : Bool} {i : Nat}

theorem packet (c : Instruction) (a : track x i=ready v)
    (w : ∀ j<42,x (i+j)=c.bits j) :
    track x (i+42)=ready (c.act v) ∧
    passes x 3 (i+41)=c.act v ∧ passes x 3 (i+7)=c.live v := by
  have q (k : Nat) (h : k≤42) : track x (i+k)=track (c.reference v) (7+k) :=
    first_block (a.trans (c.starts v).symm) k
      (fun j u => (w _ (by omega)).trans (c.cells v j (by omega)).symm)
  refine ⟨(q 42 (by decide)).trans (c.ends v),?_,?_⟩
  · rw [last_bit,Nat.add_assoc,q _ (by decide)]
    exact c.high _
  rw [last_bit,Nat.add_assoc,q _ (by decide)]
  exact c.reused _

end Rule30.Twin.Loop
