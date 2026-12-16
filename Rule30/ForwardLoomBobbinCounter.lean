import Rule30.ForwardLoomBobbinCounterReply

/-! A two-bit register changes every sweep on the unmodified Bobbin
source. Either operand can also be varied independently at the start
of any generated sweep to test the causal dependence of both outputs.
Only the unedited registers have the permanent recurrence guarantee. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage)

def value (c : Pair) : Nat → Pair
  | 0 => c
  | n+1 => inc (value c n)

theorem state (c : Pair) (n : Nat) : data (stage n) c=value c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stage,value,increment,ih]

theorem number (c : Pair) (n : Nat) :
    2*(value c n).1.toNat+(value c n).2.toNat=(2*c.1.toNat+c.2.toNat+n)%4 := by
  induction n with
  | zero => rw [value];rcases c with ⟨a,b⟩;cases a <;> cases b <;> rfl
  | succ n ih => rw [value,modulo,ih];omega

theorem repeated (l r : Bank) (c : Pair) (n : Nat) :
    let w := l++c::r
    let t := time w n
    Reads (seed w) t l (stage n) (value c n) ∧
    phase (t+(work l+low (stage n)))=2 ∧ phase (t+(work l+high (stage n)))=2 ∧
    Reads (seed w) (time w (n+1)) l (stage (n+1)) (inc (value c n)) := by
  have h := runs (l++c::r) n
  have g := runs (l++c::r) (n+1)
  dsimp only
  rw [phases h.atPhase,phases h.atPhase,←value,←state,←state]
  exact ⟨observe h,(dates _).2.2.2.1,(dates _).2.2.2.2,observe g⟩

theorem branch (l r : Bank) (c d : Pair) (n : Nat) :
    let w := l++c::r
    let t := time w n
    let i := stage n
    let z := replace (line source (seed w) t) i l d
    (∃y,line source y t=z) ∧
    ∀y,line source y t=z →
      Reads y t l i d ∧ Reads y (time w (n+1)) l (stage (n+1)) (inc d) := by
  let w := l++c::r
  let t := time w n
  let i := stage n
  let z := replace (page i w) i l d
  have h : Visible (seed w) w i t := runs w n
  dsimp only
  rw [h.atWord]
  refine ⟨⟨_,(Spool.restart z t 0).1⟩,?_⟩
  intro y e
  have ey : line source y t=z := e
  have p := (point (checked i c).1 l r).1
  have q := (point (checked i c).2.1 l r).1
  obtain ⟨a,_⟩ := List.getElem?_eq_some_iff.mp p
  obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp q
  have g : z.length=(page i w).length := by simp only [z,replace,List.length_set]
  constructor
  · change Reads y t l i d
    have lt := (dates i).2.1
    rw [Reads,peek ey _ (g.symm ▸ a),peek ey _ (g.symm ▸ b)]
    unfold z replace
    constructor
    · exact List.getElem?_set_self (by rw [List.length_set];exact a)
    rw [List.getElem?_set_ne (by omega),List.getElem?_set_self b]
  have f := produced y t
  rw [read,ey,h.atPhase,g,pageSize] at f
  have er : line source y (time w (n+1))=output (phi i) z := f
  obtain ⟨a',b'⟩ := response i l r c d
  obtain ⟨u,_⟩ := List.getElem?_eq_some_iff.mp a'
  obtain ⟨v,_⟩ := List.getElem?_eq_some_iff.mp b'
  rw [Reads,stage,peek er _ u,peek er _ v]
  exact ⟨a',b'⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
