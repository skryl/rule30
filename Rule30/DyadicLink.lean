import Rule30.DyadicFeedback

/-!
A literal change of one switch record changes just its twice-written
low site at tick 12. It affects both every later switch address and
a different nonlinear circuit that reuses the original site. The
first nonlinear return of that circuit is the first handoff in an
infinite chain of dyadic gates.
-/
namespace Rule30.Dyadic
open Diagonal.Packets
open Ground (right)

theorem Top.unique {r q : Row} {i j : Int} (h : Top r q i) (a : Top r q j) : i=j := by
  by_cases lt : i<j
  · have e := h.above j lt
    rw [a.different] at e;exact False.elim ((show ∀ a : Bool, (!a)≠a by decide) _ e)
  by_cases gt : j<i
  · have e := a.above i gt
    rw [h.different] at e;exact False.elim ((show ∀ a : Bool, (!a)≠a by decide) _ e)
  omega

def Tower.shift (c : Tower) (t : Nat) : Tower where
  seed := right c.seed t
  stride := c.stride
  pos := c.pos
  loc := c.loc
  edge := by
    intro i
    rw [← Ground.add,Nat.add_comm,Ground.add]
    exact (c.edge i).future t

namespace Core

def program (d : Bool) := Switch.alter (Switch.pad []) 0 d

def loaded (d : Bool) := Switch.row (program d) true

def panel (d : Bool) : Bits3 := ⟨!d,true,true⟩

theorem recorded (d : Bool) :
    right (loaded d) 12=Forward.put (right reference.seed 12) (-18) (!d) := by
  have a : Switch.value (Switch.pad []) true 0=true := by
    rw [Switch.value,Switch.select,Switch.padded [] 0 (by simp),Switch.eval]
    rfl
  have h := Switch.selected _ _ _ d a
  rw [Switch.eval,Bool.not_true,Bool.xor_false,Switch.post,Switch.rewire,Switch.middle,
      ← Ground.add] at h
  exact h

theorem initialized (d : Bool) :
    Holds (right (loaded d) 12) 21 (word (panel d)) := by
  rw [recorded]
  have h := begin.put 3 (!d)
  rw [show Forward.Cert.edit (word full) 3 (!d)=word (panel d) by cases d <;> decide] at h
  exact h

theorem writes (d : Bool) (k : Nat) :
    right (loaded d) (16*k+12) (Switch.ray k-18)=(!d) := by
  have a : Switch.Trail (Switch.pad []) 0 := Switch.following (Switch.padded [])
  have h := Switch.propagates a true (!d) k
  have same : Switch.value (Switch.pad []) true k=true := by
    have w := Switch.stable (p:=Switch.pad []) (Switch.padded []) true k
    simp only [List.length_nil,Nat.zero_add,Switch.eval] at w
    rw [Switch.value,Switch.select,w,Switch.padded [] k (by simp)];rfl
  have f : Switch.value (Switch.pad []) true 0=true := by
    rw [Switch.value,Switch.select,Switch.padded [] 0 (by simp),Switch.eval];rfl
  rw [Nat.zero_add,same,f] at h
  rw [show 16*k+12=12+16*k by omega,Ground.add,recorded]
  have eq : Switch.post (Switch.pad []) true 0 (!d) =
      Forward.put (right reference.seed 12) (-18) (!d) := by
    rw [Switch.post,Switch.rewire,Switch.middle,← Ground.add]
    rfl
  rw [← eq,h];cases d <;> rfl

theorem both (d : Bool) (k m : Nat) :
    right (loaded d) (16*k+12) (Switch.ray k-18)=(!d) ∧
    cells (right (loaded d) (12+256*m))=count (panel d) m := by
  rw [Ground.add (loaded d) 12]
  exact ⟨writes d k,literal (clock (initialized d) m)⟩

theorem downstream (d : Bool) : right (loaded d) 268 (-21)=(!d) := by
  have h := congrArg Bits3.c (both d 0 1).2
  simp only [cells,count,panel,next,Nat.reduceMul,Nat.reduceAdd] at h
  simpa using h

private theorem same_top {r q : Row} {n u v : Nat}
    (h : Holds r n u) (g : Holds q n v)
    (a : u >>> 1=v >>> 1) (b : u.testBit 0=(!v.testBit 0)) : Top r q (-↑n) := by
  constructor
  · intro j hj
    rw [h _ (by omega),g _ (by omega)]
    have e := congrArg (fun x => Nat.testBit x (j+n-1).toNat) a
    simp only [Nat.testBit_shiftRight] at e
    rwa [show 1+(j+n-1).toNat=(j+n).toNat by omega] at e
  rw [h _ (by omega),g _ (by omega),show (-↑n+↑n:Int).toNat=0 by omega]
  exact b

theorem addresses : reference.loc 4= -18 ∧ reference.loc 5= -20 ∧ reference.loc 6= -21 := by
  have h (i : Nat) := (reference.edge i).future 12
  have a (i : Nat) :
      Top (right reference.seed (12+256*(2^i))) (right reference.seed 12)
        (reference.loc (4+i)) := by
    have e := h (4+i)
    rw [← Ground.add,Nat.add_comm,Nat.pow_add,← Nat.mul_assoc] at e
    exact e
  have f (k : Nat) : Holds (right reference.seed (12+256*k)) 21 (word (count full k)) := by
    rw [Ground.add];exact clock begin k
  exact ⟨(a 0).unique (same_top ((f _).drop 3 (by decide)) (begin.drop 3 (by decide))
      (by decide) (by decide)),
    (a 1).unique (same_top ((f _).drop 1 (by decide)) (begin.drop 1 (by decide))
      (by decide) (by decide)),
    (a 2).unique (same_top (f _) begin (by decide) (by decide))⟩

/-- This is a time shift of the same trajectory, every 256 ticks. -/
def chain := (reference.shift 12).focus 0 4

theorem chain_seed : chain.seed=right reference.seed 12 := (reference.shift 12).zero

theorem first_handoff :
    chain.loc 0= -18 ∧ chain.loc 1= -20 ∧ chain.loc 2= -21 ∧
    chain.first 0 0=true ∧ chain.first 0 1=true := by
  obtain ⟨a,b,c⟩ := addresses
  refine ⟨a,b,c,?_,?_⟩
  · change chain.state 0 (chain.loc 0)=true
    rw [chain.zero,chain_seed,show chain.loc 0= -18 from a]
    exact congrArg Bits3.a (literal begin)
  change chain.state 1 (chain.loc 2)=true
  rw [Tower.state,chain_seed,show chain.loc 2= -21 from c,← Ground.add]
  rw [show chain.stride=256 from rfl]
  have f := congrArg Bits3.c (recurring 1)
  simp only [cells,count,full,next] at f
  exact f

end Core
end Rule30.Dyadic
