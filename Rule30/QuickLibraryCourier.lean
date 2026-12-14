import Rule30.QuickLibrarySealBank

/-!
A signal moving five physical sites west in eight ticks. Its two
addresses are 14 and 17 cells behind its edge. The next eight ticks
take the raw bit at the selected site to the other address, sometimes
inverting it. The rest of the row behind the signal is unrestricted.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal Packet Plan.Packed

def width (q : Bool) : Nat := if q then 16 else 18

def word (q b : Bool) : Nat :=
  if q then 0xa10f + 0x4000*b.toNat else 0x26e3 + 0x20000*b.toNat

def offset (q : Bool) : Nat := if q then 14 else 17

def slot (j : Int) (q : Bool) : Int := j + ↑(offset q)

def send (q b : Bool) := b ^^ (!q)

structure Ready (x : Row) (t : Nat) (j : Int) (q b : Bool) : Prop where
  aligned : Seal.phase t j=64
  clear : ∀ i<j, x i=field t i
  head : Has x j (width q) (word q b)

variable {x : Row} {t : Nat} {j : Int} {q b : Bool}

theorem Ready.read (h : Ready x t j q b) : x (slot j q)=b := by
  have low (q : Bool) : offset q<width q := by decide +revert
  have hit (q b : Bool) : (word q b).testBit (offset q)=b := by decide +revert
  rw [slot,←h.head _ (low q),hit]

theorem Ready.pair (h : Ready x t j q b) : x (j+2)=q ∧ x (j+3)=q := by
  have le (q : Bool) : 3<width q := by decide +revert
  have hit (q b : Bool) : (word q b).testBit 2=q ∧ (word q b).testBit 3=q := by
    decide +revert
  have a := le q
  change x (j+↑(2:Nat))=q ∧ x (j+↑(3:Nat))=q
  rw [←h.head 2 (by omega),←h.head 3 a]
  exact hit q b

theorem Ready.edit (h : Ready x t j q b) : Ready (Seal.edit x (slot j q)) t j q (!b) := by
  refine ⟨h.aligned,fun i hi => ?_,fun k hk => ?_⟩
  · rw [Seal.edit,if_neg (show i≠slot j q by unfold slot; omega),h.clear _ hi]
  have table (q b : Bool) (k : Fin 18) :
      (word q (!b)).testBit k.val=
        (if k.val=offset q then !(word q b).testBit k.val else (word q b).testBit k.val) := by
    decide +revert +kernel
  have le : k<18 := by unfold width at hk; split at hk <;> omega
  simp only [Seal.edit,slot,show j+↑k=j+↑(offset q) ↔ k=offset q by omega,←h.head k hk]
  exact table q b ⟨k,le⟩

theorem before {y : Row} (same : ∀ i<j, x i=y i)
    (s : Nat) (i : Int) (hi : i+2*↑s<j) : moving x s i=moving y s i := by
  apply light_cone
  intro k _ hk
  exact same k (by omega)

theorem onward (t s : Nat) : moving (field t) s=field (t+s) := by
  rw [←diagram,←diagram,←moving_add]

theorem floor {n w : Nat} (a : Seal.phase t j=64) (c : ∀ i<j, x i=field t i)
    (table : ∀ i : Fin n, w.testBit i.val=Seal.trace (64+16*n+56*i.val)) :
    Has x (j-↑n) n w := by
  intro i hi
  rw [c _ (by omega),field,show Seal.phase t (j-↑n+↑i)=(64+16*n+56*i)%72 by
    unfold Seal.phase at *; omega,trace_mod]
  exact table ⟨i,hi⟩

def source (q b : Bool) (u : Nat) :=
  join 1 (16+width q) (join 1 16 0xe07 (word q b)) u

theorem Ready.capture (h : Ready x t j q b) :
    ∃ u : Fin 128, Has x (j-16) (16+width q+7) (source q b u.val) := by
  have a : Has x (j-16) 16 0xe07 := floor h.aligned h.clear (by decide +kernel)
  have d : Has x (j-16+↑(16:Nat)) (width q) (word q b) := by
    rw [show j-16+↑(16:Nat)=j by omega]; exact h.head
  let y := fun i : Nat => x (j-16+↑(16+width q:Nat)+↑i)
  have k : pack y 7<128 := pack_lt _ _
  refine ⟨⟨pack y 7,k⟩,(a.append d).append ?_⟩
  intro i hi
  simp [pack_bit,hi,y]

private theorem crossing (q b : Bool) (u : Fin 128) :
    Packet.evolve (source q b u.val) 8 % 2^(3+width (!q))=
      word (!q) (send q b) <<< 3 := by
  cases q <;> cases b <;> decide +revert +kernel

theorem Ready.next (h : Ready x t j q b) :
    Ready (moving x 8) (t+8) (j-13) (!q) (send q b) := by
  obtain ⟨u,data⟩ := h.capture
  have le : 3+width (!q)+2*8≤16+width q+7 := by cases q <;> decide
  have get (i : Nat) (hi : i<3+width (!q)) :
      moving x 8 (j-16+↑i)=(word (!q) (send q b) <<< 3).testBit i := by
    have a := data.after 8 le i hi
    rw [←crossing q b u,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,a,moving,
      show j-16+↑i+↑(8:Nat)=j-16+↑(8:Nat)+↑i by omega]
  have align := h.aligned
  refine ⟨by unfold Seal.phase at *; omega,fun i hi => ?_,fun i hi => ?_⟩
  · by_cases e : i<j-16
    · rw [before h.clear 8 _ (by omega),onward]
    have e : (i-(j-16)).toNat<3 := by omega
    have low (v : Fin 3) : Seal.trace (v.val*56+40)=false := by decide +revert +kernel
    have f := get (i-(j-16)).toNat (by omega)
    rw [show j-16+↑(i-(j-16)).toNat=i by omega,Nat.testBit_shiftLeft,
      decide_eq_false (by omega),Bool.false_and] at f
    rw [f,field,show Seal.phase (t+8) i=((i-(j-16)).toNat*56+40)%72 by
      unfold Seal.phase at *; omega,trace_mod]
    exact (low ⟨_,e⟩).symm
  have f := get (3+i) (by omega)
  rw [show j-16+↑(3+i:Nat)=j-13+↑i by omega,Nat.testBit_shiftLeft,
    decide_eq_true (by omega),Bool.true_and,show 3+i-3=i by omega] at f
  exact f.symm

end Rule30.Quick.Seven.Library.Courier
