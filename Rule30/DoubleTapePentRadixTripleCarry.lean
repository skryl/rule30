import Rule30.DoubleTapePentRadixTripleSimulation

/-! The last output of the productive phase supplies the productive
command three turns later. It passes through two deletions as raw
commands and raw writes. The claim also holds for arbitrary choices
of the first two write sites, in the same physical program. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
open Pair (bits)
open Seven (Bits)

def base (m : Nat) := 3*m
def Live (x : Row) := Loaded x 0
def launch (b : Bool) : Value := if b then 1 else 4

theorem phase0 (m : Nat) : rules (base m)=issue := if_pos (by unfold base;omega)
theorem phase1 (m : Nat) : rules (base m+1)=pop := if_neg (by unfold base;omega)
theorem phase2 (m : Nat) : rules (base m+2)=pop := if_neg (by unfold base;omega)
theorem phase3 (m : Nat) : rules (base m+3)=issue := (periodic _).trans (phase0 _)

theorem erase (a b c : Bool) : advance pop (bits a b c)=bits b c false := by
  cases a <;> cases b <;> cases c <;> rfl

theorem fired (c : Bool) : advance issue (bits c false false)=launch c := by
  cases c <;> rfl

theorem answers (a b : Bool) : emitC issue.gate a b issue.w=(a && !b) := by
  cases a <;> cases b <;> rfl

structure Carry (x : Row) (m : Nat) (a b c : Bool) : Prop where
  third : InputScan x rules (base m+1) a b c
  second : InputScan (run x period) rules (base m+2) b c false
  first : InputScan (run (run x period) period) rules (base m+3) c false false
  move : run x 66389 1460=c
  promote : run (run x period) 64348 2402=c
  branch : Ready (run (run (run x period) period) period) rules (base m+4) (launch c)

variable {x : Row} {m : Nat} {a b c : Bool} {i : Value}

theorem carry (g : Ready x rules (base m+1) (bits a b c)) : Carry x m a b c := by
  have h := g.next
  rw [phase1,erase] at h
  have q := h.next
  rw [phase2,erase] at q
  have t := q.next
  rw [phase3,fired] at t
  have v := g.feedback.2.2.2.2.1
  have u := h.feedback.2.2.2.1
  rw [run_add,(installed h).two.bit] at v
  rw [run_add,(installed q).one.bit] at u
  exact ⟨installed g,installed h,installed q,v.symm,u.symm,t⟩

theorem gate (g : Ready x rules (base m) i) (a b : Bool) :
    let z := putAB x a b
    run z 2041 518=(a && !b) ∧
      Carry (run z 3148) m a b (run z 2041 518) := by
  have h := g.gate a b
  dsimp only at h ⊢
  rw [h.1]
  exact ⟨by rw [phase0,answers],carry h.2.1⟩

theorem forced (g : Ready x rules (base m) i) (a b c : Bool) :
    Carry (run (putABC x a b c) 1107) m a b c := carry (g.write a b c).1

theorem returns (g : Ready x rules (base m) i) :
    let a := run x 64348 2402
    let b := run x 66389 1460
    let c := run x 68430 518
    c=(a && !b) ∧ Carry (run x period) m a b c := by
  have h := g.round.pins
  dsimp only at h ⊢
  rw [h.2.2,h.1,h.2.1]
  exact ⟨by rw [phase0,answers],carry g.next⟩

theorem Live.source (g : Live x) (m : Nat) :
    Ready (orbit x (base m)) rules (base m) 0 := by
  have h := Loaded.after g (base m)
  rw [follows,Queue.tape.round] at h
  have e : slot (base m)=0 ∨ slot (base m)=3 := by
    have v : (slot (base m)).val%3=0 := by rw [←slot.mod];unfold base;omega
    exact (by decide : ∀j : Slot,j.val%3=0 → j=0 ∨ j=3) _ v
  rcases e with e|e <;> rw [e] at h <;> exact h

theorem Live.chain (g : Live x) (m : Nat) :
    let z := orbit x (base m)
    (run z 64348 2402,run z 66389 1460,run z 68430 518)=(true,false,true) ∧
    Carry (run z period) m true false true := by
  have h := g.source m
  have t := h.round.pins
  rw [phase0] at t
  have v := h.next
  rw [phase0] at v
  dsimp only
  refine ⟨?_,carry v⟩
  rw [t.2.2,t.1,t.2.1]
  rfl

theorem Live.branch (g : Live x) (m : Nat) (d : Bool) :
    let z := orbit x (base m)
    Ready (run (changed z d) 9295) rules (base m+1)
      (Queue.input (if d then [true,false,true] else [])) := by
  have h := (g.source m).round.head d
  rw [phase0] at h
  cases d <;> exact h

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
