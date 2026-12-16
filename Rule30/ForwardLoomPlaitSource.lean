import Rule30.ForwardLoomPlait

/-! Distinct operands disagree before the shorter operand ends.
Both operands may be independently padded. Even a scan limit
taken from one operand alone suffices. -/
namespace Rule30.ForwardLoom.Plait
open Bobbin.Fifo
open Bobbin.Fifo.Depth
open HiddenTile.Ivy.Fifo (Word)

def intact (i j : Nat) : Nat → Bool
  | 0 => true
  | k+1 => intact i j k && (label i k == label j k)

theorem close (i j n : Nat) :
    intact i j n=true ↔ ∀k,k<n → label i k=label j k := by
  induction n with
  | zero => simp [intact]
  | succ n ih =>
    rw [intact,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨a,b⟩ k l
      by_cases h : k=n
      · rwa [h]
      exact a k (by omega)
    intro h
    exact ⟨fun k l => h k (by omega),h n (by omega)⟩

theorem agreement {u v : Word}
    (h : ∀k,k<u.length → k<v.length → u[k]?.getD false=v[k]?.getD false) :
    (∃w,u++w=v) ∨ ∃w,v++w=u := by
  induction u generalizing v with
  | nil => exact .inl ⟨v,rfl⟩
  | cons a u ih =>
    cases v with
    | nil => exact .inr ⟨a::u,rfl⟩
    | cons b v =>
      have e : a=b := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      subst b
      have q : ∀k,k<u.length → k<v.length → u[k]?.getD false=v[k]?.getD false :=
        fun k l r => h (k+1) (Nat.succ_lt_succ l) (Nat.succ_lt_succ r)
      rcases ih q with ⟨w,a⟩|⟨w,a⟩
      · exact .inl ⟨w,by rw [List.cons_append,a]⟩
      exact .inr ⟨w,by rw [List.cons_append,a]⟩

theorem compare {i j n : Nat} (l : min (span i) (span j) ≤ n) :
    intact i j n=true ↔ i=j := by
  rw [close]
  constructor
  · intro h
    rw [size,size] at l
    rcases agreement (u:=labels i) (v:=labels j) (fun k v u => h k (by omega)) with
      ⟨w,e⟩|⟨w,e⟩
    · exact prefixFree e
    exact (prefixFree e).symm
  rintro rfl _ _
  rfl

theorem enough {i j k : Nat} (h : intact i j k=true) (e : i≠j) :
    k<span i ∧ k<span j := by
  have a : ¬ min (span i) (span j) ≤ k := fun l => e ((compare l).mp h)
  omega

theorem right (i j k : Nat) (e : intact i j k=true) (l : k<span i) : k<span j := by
  by_cases h : i=j
  · rwa [←h]
  exact (enough e h).2

def tape (i j : Nat) := blocks (tree i) ++ blocks (tree j)

theorem scanned (i j : Nat) : scan 0 (tape i j)=pair i j := by
  rw [tape,scan.append,readBlocks,show (State.mk 0 (digits (tree i))).write=0 from rfl,readBlocks]
  rfl

theorem generated (i j : Nat) :
    read (tape (i+1) (j+1)) (stamp (tape (i+1) (j+1)) 1)=pair i j := by
  rw [Bobbin.Fifo.exact,scanned,turns,turns,peel]

theorem bare : read (tape 0 0) (stamp (tape 0 0) 1)=⟨3,[]⟩ := by
  rw [Bobbin.Fifo.exact,scanned,turns,turns,matched]

theorem highLeft (j : Nat) :
    read (tape 0 (j+1)) (stamp (tape 0 (j+1)) 1)=⟨4,escaped (tree j)⟩ := by
  rw [Bobbin.Fifo.exact,scanned,turns,turns,leftFirst]

theorem highRight (i : Nat) :
    read (tape (i+1) 0) (stamp (tape (i+1) 0) 1)=⟨4,digits (tree i)⟩ := by
  rw [Bobbin.Fifo.exact,scanned,turns,turns]
  change send 0 (digits (lift (tree i))++digits base)=_
  rw [send.append,(decode _).1,show send 0 (digits base)=⟨4,[]⟩ from rfl]
  simp [pre]

theorem decision {i j n : Nat} (l : min (span (2*i)) (span (2*j)) ≤ n) :
    intact (2*i) (2*j) n=true ↔ stops (tape (2*i) (2*j)) := by
  rw [compare l,tape,eqRaw]
  omega

end Rule30.ForwardLoom.Plait
