import Rule30.RingSwitch

/-!
Compile the switch settings at time zero. The inverse scans and
all intermediate states arise from ordinary ticks of that one
finite row. The forward rule has a finite dependency interval, so
all changes to the initial row lie in bounded blocks over the opcodes.
-/
namespace Rule30.RingScan

variable {x y : Tape} {j p k i m n : Nat} {s : Source}

theorem local_steps (t i : Nat) (h : ∀ r,r≤i → i≤r+2*t → x r=y r) :
    steps x t i=steps y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega) (by omega)
  | succ t ih =>
    have a (k : Nat) (lo : k≤i) (hi : i≤k+2) : steps x t k=steps y t k :=
      ih k (fun _ _ _ => h _ (by omega) (by omega))
    rw [steps,steps]
    match i with
    | 0 => exact a _ (by omega) (by omega)
    | 1 => rw [push,push,a 1 (by omega) (by omega),a 0 (by omega) (by omega)]
    | i+2 =>
      rw [push,push,a (i+2) (by omega) (by omega),a (i+1) (by omega) (by omega),
        a i (by omega) (by omega)]

theorem first_difference (t : Nat) (h : ∀ r<i,x r=y r) (diff : x i≠y i) :
    steps x t i≠steps y t i := by
  induction t with
  | zero => exact diff
  | succ t ih =>
    have a (k : Nat) (lt : k<i) : steps x t k=steps y t k :=
      local_steps _ _ (fun _ _ _ => h _ (by omega))
    rw [steps,steps]
    match i with
    | 0 => exact ih
    | 1 =>
      rw [push,push,a 0 (by decide)]
      exact fun e => ih (Bool.xor_left_inj.mp e)
    | i+2 =>
      rw [push,push,a i (by omega),a (i+1) (by omega)]
      exact fun e => ih (Bool.xor_left_inj.mp e)

namespace Setup
variable (g : Setup)

noncomputable def encodedTape (n j : Nat) (c : Code) (m : Nat) :=
  write (g.src.tape n) j (g.src.size n) c m

noncomputable def compile (n j : Nat) (c : Code) (m : Nat) :=
  steps (g.encodedTape n j c m) (g.pass n)

theorem unedited (n : Nat) : steps (g.src.tape n) (g.pass n)=g.input := by
  have a : g.src.tape n=passes g.input (g.pass n) := by
    rw [pass,passes_add,g.init];rfl
  rw [a,cancel]

theorem unchanged (n j : Nat) (c : Code) (m i : Nat)
    (h : ∀ k<m,i<loc j (g.src.size n) k ∨ loc j (g.src.size n) k+1+2*g.pass n<i) :
    g.compile n j c m i=g.input i := by
  conv => rhs;rw [← g.unedited n]
  apply local_steps
  intro r hr e
  apply stable
  intro l hl
  rcases h l hl with a|a <;> omega

theorem outside (n j : Nat) (c : Code) (m i : Nat)
    (hi : loc j (g.src.size n) m+1+2*g.pass n<i) :
    g.compile n j c m i=g.input i := by
  apply g.unchanged
  intro l hl
  have a := loc_le j (g.src.size n) (show l≤m by omega)
  omega

theorem read (n j : Nat) (c : Code) (m i : Nat) (hi : i<g.width n) :
    atTime (g.compile n j c m) (g.tick n) i=g.encodedTape n j c m i := by
  rw [tick,readout _ _ _ _ hi,compile,reverse_cancel]

theorem next (n j : Nat) (c : Code) (m i : Nat) (hi : i<g.width (n+1)) :
    atTime (g.compile n j c m) (g.tick (n+1)) i=scan (g.encodedTape n j c m) i := by
  rw [tick,readout _ _ _ _ hi,compile,
    show g.pass (n+1)=g.pass n+1 by rfl,passes,reverse_cancel]

theorem has_room (n j m : Nat)
    (hj : j<g.src.edge (n+1)+2+4*g.src.size n) (hm : m≤3*n+3) :
    loc j (g.src.size n) m+1<g.width n := by
  have z := g.room n
  rw [Nat.mul_add] at z
  have h := (ring g.src n).small
  have a := Nat.mul_le_mul_right m h
  have b := Nat.mul_le_mul_left (g.src.edge n) hm
  rw [Nat.mul_add,Nat.mul_left_comm _ 3] at b
  have e := sufficient g.src n
  rw [edge_step] at hj
  rw [loc,Nat.mul_assoc]
  omega

def Panel (x : Tape) (t r j p : Nat) (c : Code) (m : Nat) : Prop := ∀ k<m,
  let i := loc j p k
  atTime x t i=(c k).left ∧ atTime x t (i+1)=(c k).right ∧
  atTime x r i=(!(c k).left) ∧ atTime x r (i+1)=fold c (k+1)

theorem execute (d : g.src.Doubles n) :
    ∃ j,g.src.edge (n+1)+2≤j ∧ j<g.src.edge (n+1)+2+4*g.src.size n ∧
    g.src.Trigger n j ∧ ∀ (c : Code) (m : Nat), m≤3*n+3 →
      Panel (g.compile n j c m) (g.tick n) (g.tick (n+1)) j (g.src.size n) c m := by
  obtain ⟨j,a,b,t⟩ := find_trigger d _ (Nat.le_refl _)
  refine ⟨j,a,b,t,?_⟩
  intro c m hm k hk
  have w := g.has_room n j k b (by omega)
  have l := g.larger n
  have e := switches d t a c m k hk
  dsimp only
  rw [g.read _ _ _ _ _ (by omega),g.read _ _ _ _ _ (by omega),
    g.next _ _ _ _ _ (by omega),g.next _ _ _ _ _ (by omega)]
  exact e

end Setup
end Rule30.RingScan
