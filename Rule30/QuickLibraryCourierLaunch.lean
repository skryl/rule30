import Rule30.QuickLibraryCourierGate

/-!
Three independent literal inputs. At tick 32 a NOR-derived command
chooses where to store the payload with a sign. At tick 40 the raw
payload is at the opposite address. Every eight ticks the controller
and one of the two physical record sites move on together.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal Packet Plan.Packed

def pattern (i l b : Bool) : Nat := 0x20703a03+4*i.toNat+8*l.toNat+256*b.toNat

def seed (j : Int) (i l b : Bool) : Row := fun v =>
  if j≤v ∧ v<j+10 then (pattern i l b).testBit (v-j).toNat else plate v

def command (i l : Bool) : Bool := !(i || l)

theorem literal (j : Int) (i l b : Bool) :
    seed j i l b (j+2)=i ∧ seed j i l b (j+3)=l ∧ seed j i l b (j+8)=b := by
  have table (i l b : Bool) : (pattern i l b).testBit 2=i ∧
      (pattern i l b).testBit 3=l ∧ (pattern i l b).testBit 8=b := by
    decide +revert +kernel
  simp only [seed,if_pos (show j≤j+2 ∧ j+2<j+10 by omega),
    if_pos (show j≤j+3 ∧ j+3<j+10 by omega),if_pos (show j≤j+8 ∧ j+8<j+10 by omega),
    show (j+2-j).toNat=2 by omega,show (j+3-j).toNat=3 by omega,show (j+8-j).toNat=8 by omega]
  exact table i l b

theorem variant (j : Int) (i l b : Bool) :
    seed j i l (!b)=Seal.edit (seed j i l b) (j+8) := by
  have table (i l b : Bool) (k : Fin 10) : (pattern i l (!b)).testBit k.val=
      if k.val=8 then !(pattern i l b).testBit k.val else (pattern i l b).testBit k.val := by
    decide +revert +kernel
  funext v
  rw [seed,Seal.edit,seed]
  by_cases e : j≤v ∧ v<j+10
  · simp only [if_pos e,show v=j+8 ↔ (v-j).toNat=8 by omega]
    exact table i l b ⟨(v-j).toNat,by omega⟩
  rw [if_neg e,if_neg (show v≠j+8 by omega),if_neg e]

variable {x : Row} {t : Nat} {j : Int} {i l b : Bool}

theorem patch (a : Seal.phase 0 j=64) (i l b : Bool) : Patch (seed j i l b) j (j+9) := by
  refine ⟨fun v h => if_neg (by omega),fun v h => if_neg (by omega),?_⟩
  intro eq
  have e := congrFun eq j
  have h (i l b : Bool) : (pattern i l b).testBit 0=true := by decide +revert +kernel
  rw [seed,if_pos (by omega),show (j-j).toNat=0 by omega,h,plate,field,a] at e
  exact (by decide +kernel : true≠Seal.trace 64) e

structure Loaded (x : Row) (t : Nat) (j : Int) (i l b : Bool) : Prop where
  aligned : Seal.phase t j=64
  clear : ∀ v<j, x v=field t v
  raw : Has x j 30 (pattern i l b)

theorem loaded (a : Seal.phase 0 j=64) (i l b : Bool) : Loaded (seed j i l b) 0 j i l b := by
  refine ⟨a,fun v h => if_neg (by omega),fun k hk => ?_⟩
  rw [seed]
  split
  · rw [show (j+↑k-j).toNat=k by omega]
  next e =>
    have tab (i l b : Bool) (k : Fin 30) (h : 10≤k.val) :
        (pattern i l b).testBit k.val=Seal.trace (64+56*k.val) := by
      decide +revert +kernel
    rw [plate,field,show Seal.phase 0 (j+↑k)=(64+56*k)%72 by
      unfold Seal.phase at *; omega,trace_mod]
    exact tab i l b ⟨k,hk⟩ (by dsimp; omega)

private def block (i l b : Bool) := join 1 64 0xe070381c0e07038 (pattern i l b)

private theorem begin_check (i l b : Bool) :
    Packet.evolve (block i l b) 32 % 2^(12+width (i || l))=
      join 1 12 0xe0 (word (i || l) (send (i || l) b)) := by
  decide +revert +kernel

theorem Loaded.first (h : Loaded x t j i l b) :
    Ready (moving x 32) (t+32) (j-52) (i || l) (send (i || l) b) := by
  have a : Has x (j-64) 64 0xe070381c0e07038 :=
    floor h.aligned h.clear (by decide +kernel)
  have p : Has x (j-64+↑(64:Nat)) 30 (pattern i l b) := by
    rw [show j-64+↑(64:Nat)=j by omega]; exact h.raw
  have f : 12+width (i || l)+2*32≤64+30 := by unfold width; split <;> decide
  have ready : Has x (j-64) (64+30) (block i l b) := a.append p
  have get (k : Nat) (hk : k<12+width (i || l)) :
      moving x 32 (j-64+↑k)=
       (join 1 12 0xe0 (word (i || l) (send (i || l) b))).testBit k := by
    rw [←begin_check,Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,
      ready.after 32 f _ hk,moving,show j-64+↑k+↑(32:Nat)=j-64+↑(32:Nat)+↑k by omega]
  have align := h.aligned
  refine ⟨by unfold Seal.phase at *; omega,fun v hv => ?_,fun k hk => ?_⟩
  · by_cases c : v<j-64
    · rw [before h.clear 32 _ (by omega),onward]
    let k := (v-(j-64)).toNat
    have e : k<12 := by unfold k; omega
    have low (v : Fin 12) : (0xe0 : Nat).testBit v.val=Seal.trace (40+56*v.val) := by
      decide +revert +kernel
    have z := get k (by omega)
    have d := join_left (L:=1) (x:=0xe0) (y:=word (i || l) (send (i || l) b))
      (j:=0) (by decide) e
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at d
    rw [show j-64+↑k=v by unfold k; omega,d] at z
    rw [z,field,show Seal.phase (t+32) v=(40+56*k)%72 by
      unfold k; unfold Seal.phase at *; omega,trace_mod]
    exact low ⟨_,e⟩
  have z := get (12+k) (by omega)
  have d := join_right (L:=1) (n:=12) (i:=12+k) (x:=0xe0)
    (y:=word (i || l) (send (i || l) b)) (j:=0) (by omega)
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero,show 12+k-12=k by omega] at d
  rw [show j-64+↑(12+k:Nat)=j-52+↑k by omega,d] at z
  exact z.symm

theorem Loaded.start (h : Loaded x t j i l b) :
    Ready (moving x 40) (t+40) (j-65) (command i l) b := by
  have a := h.first.next
  rw [←moving_add,show t+32+8=t+40 by omega,show j-52-13=j-65 by omega,
    show send (i || l) (send (i || l) b)=b by cases b <;> cases (i || l) <;> rfl] at a
  exact a

end Rule30.Quick.Seven.Library.Courier
