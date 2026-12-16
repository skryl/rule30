import Rule30.CyclicScanBobbinCircuitRunout

/-! A final residue zero converts the generated Boolean into exhaustion. A false result keeps producing a zero-position one forever. A true result gives [3,0], then [1], [3], and no more ones. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

theorem persists (s : State) (e : s.ones=[]) (n : Nat) : turns s n=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turns,ih,turn,e,send.nil]
    cases s with
    | mk q w =>
      change w=[] at e
      rw [e]

theorem drainAfter (s : State) (n : Nat) : drains s ↔ drains (turns s n) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by rw [←turns.add,Nat.add_comm,turns.add,persists _ h,h]⟩
  rintro ⟨k,h⟩
  exact ⟨n+k,by rw [turns.add,h]⟩

theorem verdict (b : Bool) : drains ⟨0,pulse b++[0]⟩ ↔ b=true := by
  cases b
  · have h (n : Nat) : turns ⟨0,[0]⟩ n=⟨0,[0]⟩ := by
      induction n with
      | zero => rfl
      | succ n ih => rw [turns,ih];rfl
    refine iff_of_false ?_ (by decide)
    rintro ⟨n,u⟩
    change (turns ⟨0,[0]⟩ n).ones=[] at u
    rw [h] at u
    contradiction
  exact iff_of_true ⟨3,rfl⟩ rfl

namespace Formula

variable {ι : Type}

def test (g : Formula ι) : Board ι := g.compile ++ fixed (3*g.depth) [0]

theorem final (σ : ι → Bool) (g : Formula ι) :
    turns (scan 0 (tape σ g.test)) (3*g.depth)=⟨0,pulse (g.value σ)++[0]⟩ := by
  rw [test,scanned,values.append]
  exact ((g.correct σ (Nat.le_refl _)).append (fixed.produces σ _ _)).done

theorem decides (σ : ι → Bool) (g : Formula ι) :
    (∃t,line source (tape σ g.test) t=[]) ↔ g.value σ=true := by
  rw [halt,drainAfter _ (3*g.depth),final,verdict]

theorem locked (σ : ι → Bool) (g : Formula ι) (h : g.value σ=false) (k : Nat) :
    read (tape σ g.test) (stamp (tape σ g.test) (3*g.depth+k))=⟨0,[0]⟩ := by
  rw [exact,turns.add,final,h]
  induction k with
  | zero => rfl
  | succ k ih => rw [turns,ih];rfl

end Formula

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
