import Rule30.ForwardLoomBobbinFifo

/-! Counting how many independently split FIFO outputs are needed
to transmit a first message past an independently varying second one.
There is no length bound on the code or controllers in this argument. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block
set_option Elab.async false

private theorem agree {a b c d b' c' d' : Tape}
    (x : a++b=c++d) (y : a++b'=c'++d') (l : c.length=c'.length)
    (t : c.length≤a.length) : c=c' := by
  have u := congrArg (List.take c.length) x
  have v := congrArg (List.take c.length) y
  rw [List.take_append_of_le_length t,List.take_left] at u
  rw [List.take_append_of_le_length t,l,List.take_left,←l] at v
  exact u.symm.trans v

/-- At each success the real output splits into a word from i
and a word from j. The required output carries j in the middle and
returns i behind it. Only that implication is needed. -/
def Grid (n m : Nat) (hit : Nat → Nat → Prop) :=
  ∃f g p q r : Nat → Tape,
    (∀i j,hit i j → f i++g j=p i++q j++r i) ∧
    (∀j k,(q j).length=(q k).length) ∧ (∀i k,(r i).length=(r k).length) ∧
    (∀j k,j<m → k<m → q j=q k → j=k) ∧
    (∀i k,i<n → k<n → r i=r k → i=k)

def Rare (m : Nat) (hit : Nat → Nat → Prop) (i j : Nat) :=
    hit i j ∧ ∀k,k<m → hit i k → k=j

variable {n m i j k : Nat} {hit : Nat → Nat → Prop}

/-- If a success does not force j for the given i, the part
produced from j alone must contain the whole returned message. -/
theorem Grid.unique (e : Grid n m hit) (a : i<n) (b : k<n) (d : j<m)
    (x : hit i j) (y : hit k j) (l : ¬Rare m hit i j) : i=k := by
  obtain ⟨f,g,p,q,r,split,ql,rl,qi,ri⟩ := e
  have h : (r i).length≤(g j).length := by
    apply Nat.le_of_not_gt
    intro small
    apply l
    refine ⟨x,?_⟩
    intro t lt z
    have u := congrArg List.length (split _ _ x)
    simp only [List.length_append] at u
    have len : (p i++q j).length=(p i++q t).length := by
      rw [List.length_append,List.length_append,ql j t]
    have r' : (p i++q j).length≤(f i).length := by rw [List.length_append];omega
    exact qi _ _ lt d (List.append_cancel_left
      (agree (split _ _ x) (split _ _ z) len r').symm)
  have v := congrArg List.reverse (split _ _ x)
  have w := congrArg List.reverse (split _ _ y)
  simp only [List.reverse_append] at v w
  exact ri _ _ a b (List.reverse_inj.mp (agree v w
    (by rw [List.length_reverse,List.length_reverse,rl i k])
    (by rwa [List.length_reverse,List.length_reverse])))

variable {α β : Type}

def pairs (a : List α) (b : List β) := a.flatMap fun x => b.map fun y => (x,y)

theorem pairs.size (a : List α) (b : List β) : (pairs a b).length=a.length*b.length := by
  induction a with
  | nil => simp [pairs]
  | cons x a ih =>
    rw [pairs,List.flatMap_cons,←pairs,List.length_append,List.length_map,
      ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pairs.mem {a : List α} {b : List β} {x : α} {y : β} :
    (x,y)∈pairs a b ↔ x∈a ∧ y∈b := by simp [pairs]

private theorem count (s : List Nat) (pool : List α) (P : Nat → α → Prop)
    (nd : s.Nodup) (cover : ∀i∈s,∃c∈pool,P i c)
    (one : ∀i∈s,∀j∈s,∀c∈pool,P i c → P j c → i=j) : s.length≤pool.length := by
  classical
  induction s generalizing pool with
  | nil => exact Nat.zero_le _
  | cons i s ih =>
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨c,inPool,yes⟩ := cover i (.head _)
    have small := ih (pool.erase c) nd' (by
      intro j z
      obtain ⟨d,e,g⟩ := cover j (.tail _ z)
      have ne : d≠c := by
        intro a
        subst d
        exact miss ((one j (.tail _ z) i (.head _) c inPool g yes) ▸ z)
      exact ⟨d,(List.mem_erase_of_ne ne).mpr e,g⟩)
      (fun j x k y d h => one j (.tail _ x) k (.tail _ y) d (List.mem_of_mem_erase h))
    rw [List.length_erase_of_mem inPool] at small
    have := List.length_pos_of_mem inPool
    rw [List.length_cons]
    omega

private theorem tally (n : Nat) (pool : List α) (P : Nat → α → Prop)
    (cover : ∀i,i<n → ∃c∈pool,P i c)
    (one : ∀i,i<n → ∀j,j<n → ∀c∈pool,P i c → P j c → i=j) : n≤pool.length := by
  simpa using count (List.range n) pool P List.nodup_range
    (fun i l => cover i (List.mem_range.mp l))
    (fun i l j h => one i (List.mem_range.mp l) j (List.mem_range.mp h))

/-- With n independent first messages and n² second messages,
fewer than n choices cannot cover all inputs. This counts choices,
not a maximum number of elapsed sweeps. -/
theorem capacity (n m : Nat) (pool : List α) (P : α → Nat → Nat → Prop)
    (space : n*n≤m) (grid : ∀c∈pool,Grid n m (P c))
    (cover : ∀i,i<n → ∀j,j<m → ∃c∈pool,P c i j) : n≤pool.length := by
  apply Nat.le_of_not_gt
  intro few
  have room : ∃j,j<m ∧ ∀c∈pool,∀i,i<n → ¬Rare m (P c) i j := by
    apply Classical.byContradiction
    intro no
    have used (j : Nat) (h : j<m) : ∃x∈pairs pool (List.range n),
        Rare m (P x.1) x.2 j := by
      apply Classical.byContradiction
      intro miss
      exact no ⟨j,h,fun c l i r z => miss ⟨(c,i),pairs.mem.mpr ⟨l,List.mem_range.mpr r⟩,z⟩⟩
    have b := tally m (pairs pool (List.range n)) (fun j x => Rare m (P x.1) x.2 j)
      used (fun j h _ _ _ _ x y => y.2 j h x.1)
    rw [pairs.size,List.length_range] at b
    exact Nat.not_lt_of_ge (Nat.le_trans space b)
      (Nat.mul_lt_mul_of_pos_right few (by omega))
  obtain ⟨j,h,safe⟩ := room
  have b := tally n pool (fun i c => P c i j) (fun i l => cover i l j h)
    (fun i l _ r c a x y => (grid c a).unique l r h x y (safe c a i l))
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Block
