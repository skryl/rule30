import Rule30.DyadicCore

/-!
On the same reference row, the first switch executes again with
genuinely different old operands. Its controller output becomes the
next old controller on the original ray. Changing that single output
retains the replacement through the gap and changes the next write.
-/
namespace Rule30.Dyadic.Core
open Diagonal.Packets
open Ground (right)
open Packet

def header (d e : Bool) := (if d then 0x17eff4c else 0x17eff0a)+e.toNat

def live (d e : Bool) := 0x19a9aa2+64*d.toNat+e.toNat

def epoch (k : Nat) (d : Bool) := 2048*k+256*d.toNat

def flag (k : Nat) := decide (k%2=0)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
private theorem half (d e : Bool) : evolve (header d e) 2048=header d (!e) := by
  decide +revert +kernel

private theorem short (e : Bool) : evolve (header false e) 256=header true e := by
  decide +revert +kernel

theorem input (k : Nat) (d : Bool) :
    Holds (right reference.seed (epoch k d)) 24 (header d (flag k)) := by
  induction k with
  | zero =>
    cases d with
    | false =>
      rw [show epoch 0 false=0 by decide,show right reference.seed 0=reference.seed by
        funext i;simp [right,run]]
      exact seed
    | true =>
      have a := seed.evolve 256
      change Holds _ _ (evolve (header false true) 256) at a
      rw [short] at a;exact a
  | succ k ih =>
    have a := ih.evolve 2048
    rw [half,← Ground.add,show epoch k d+2048=epoch (k+1) d by unfold epoch;omega,
        show (!flag k)=flag (k+1) by
          by_cases h : k%2=0
          · simp [flag,h,show (k+1)%2=1 by omega]
          simp [flag,h,show (k+1)%2=0 by omega]] at a
    exact a

structure Visit (r : Row) (d e : Bool) : Prop where
  low : r (-18)=d
  high : r (-17)=false
  x : r 0=true
  first : right r 11 (-18)=d
  selector : right r 11 (-17)=true
  side : right r 11 (-16)=false
  old : right r 11 (-24)=e
  second : right r 12 (-18)=(!d)
  controller : right r 16 (-24)=(e ^^ d)

variable {r : Row} {d e : Bool}

private theorem observed (d e : Bool) :
    let u := header d e
    let v := live d e
    u.testBit 6=d ∧ u.testBit 7=false ∧ u.testBit 24=true ∧
    evolve u 11=v ∧ v.testBit 6=d ∧ v.testBit 7=true ∧ v.testBit 8=false ∧
    v.testBit 0=e ∧ (evolve u 12).testBit 6=(!d) ∧ (evolve u 16).testBit 0=(e ^^ d) := by
  decide +revert +kernel

theorem visit (h : Holds r 24 (header d e)) : Visit r d e := by
  obtain ⟨a,b,c,z,f,g,k,m,v,w⟩ := observed d e
  have t := h.evolve 11
  rw [z] at t
  exact ⟨(h.atSite 18 (by decide)).trans a,(h.atSite 17 (by decide)).trans b,
    (h.atSite 0 (by decide)).trans c,(t.atSite 18 (by decide)).trans f,
    (t.atSite 17 (by decide)).trans g,(t.atSite 16 (by decide)).trans k,
    (t.atSite 24 (by decide)).trans m,((h.evolve 12).atSite 18 (by decide)).trans v,
    ((h.evolve 16).atSite 24 (by decide)).trans w⟩

theorem unedited (k : Nat) (d : Bool) :
    Visit (right reference.seed (epoch k d)) d (flag k) := visit (input k d)

def gap (d : Bool) := if d then 2048 else 256

theorem arrival (h : Holds r 24 (header d e)) :
    Visit (right r (gap d)) true (e ^^ d) := by
  apply visit
  have a := h.evolve (gap d)
  cases d
  · rw [gap,if_neg (by decide),short] at a
    rw [Bool.xor_false]
    exact a
  rw [gap,if_pos rfl,half] at a
  rw [Bool.xor_true]
  exact a

def test (r : Row) (u : Bool) := Forward.put (right r 16) (-24) u

theorem retain (h : Holds r 24 (header d e)) (u : Bool) :
    let v := test r u
    right v (gap d-5) (-24)=u ∧
    right v (gap d-5) (-18)=true ∧ right v (gap d-5) (-17)=true ∧
    right v (gap d) (-24)=(!u) := by
  have a := arrival h
  have eq : 16+(gap d-5)=gap d+11 := by cases d <;> decide
  dsimp only [test]
  rw [Mini.Contact.difference,Mini.Contact.off (by decide),Mini.Contact.off (by decide),
    Mini.Contact.difference,← Ground.add,← Ground.add,eq,Nat.add_comm 16,
    Ground.add r (gap d) 11,Ground.add r (gap d) 16,
    (visit h).controller,a.old,a.first,a.selector,a.controller]
  cases e <;> cases d <;> cases u <;> decide

theorem causal (k : Nat) (d u : Bool) :
    let r := right reference.seed (epoch k d)
    right (test r u) (gap d-5) (-24)=u ∧
    right (test r u) (gap d) (-24)=(!u) :=
  ⟨(retain (input k d) u).1,(retain (input k d) u).2.2.2⟩

end Rule30.Dyadic.Core
