import Rule30.ForwardLoomBobbinFifo

/-! The fresh signal leaves a residue-three daughter after the
survivors. When consumed this restores write phase four. Every
remaining pair of residues zero and four then grows by two highs
per three complete sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
set_option Elab.async false
set_option maxRecDepth 10000

def ones (r : Nat) : Tape := List.replicate r 1
def ribs (r : Nat) (a b : Tape) := ones r++(a++(ones r++b))
def first (r : Nat) := ribs r [0] [4]
def second (r : Nat) := ribs r [4] [1,2]
def third (r : Nat) := ribs r [1,2] [1,0]

def bank (u : Tape) : Nat → Tape
  | 0 => []
  | m+1 => u++bank u m

theorem copy (r : Nat) (u : Tape) : send 4 (ones r++u)=pre (ones r) (send 4 u) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [ones,List.replicate_succ,←ones,List.cons_append,send.cons,
      show next 4 1=4 from rfl,ih]
    rfl

theorem rib (r : Nat) (a b c d : Tape)
    (h : send 4 a=⟨4,c⟩) (g : send 4 b=⟨4,d⟩) :
    send 4 (ribs r a b)=⟨4,ribs r c d⟩ := by
  rw [ribs,copy,send.append,h]
  change pre (ones r) (pre c (send 4 (ones r++b)))=_
  rw [copy,g]
  rfl

theorem loop (r : Nat) :
    send 4 (first r)=⟨4,second r⟩ ∧ send 4 (second r)=⟨4,third r⟩ ∧
    send 4 (third r)=⟨4,first (r+1)⟩ := by
  refine ⟨rib _ _ _ _ _ rfl rfl,rib _ _ _ _ _ rfl rfl,?_⟩
  have g : send 4 (third r)=⟨4,ribs r [1,0] [1,4]⟩ := rib _ _ _ _ _ rfl rfl
  rw [g,first,ribs,ribs,ones,ones,List.replicate_succ']
  simp [List.append_assoc]

theorem copied (m : Nat) {u v : Tape} (e : send 4 u=⟨4,v⟩) :
    send 4 (bank u m)=⟨4,bank v m⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [bank,send.append,e]
    change pre v (send 4 (bank u m))=_
    rw [ih]
    rfl

theorem stages (m r : Nat) :
    turns ⟨4,bank (first 0) m⟩ (3*r)=⟨4,bank (first r) m⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ,turns,turns,turns,ih]
    change turn (turn (send 4 (bank (first r) m)))=_
    rw [copied m (loop r).1]
    change turn (send 4 (bank (second r) m))=_
    rw [copied m (loop r).2.1]
    exact copied m (loop r).2.2

theorem bankSize (r m : Nat) :
    (bank (first r) m).length=(2*r+2)*m := by
  induction m with
  | zero => simp [bank]
  | succ m ih =>
    have u : (first r).length=2*r+2 := by simp [first,ribs,ones];omega
    rw [bank,List.length_append,u,ih,Nat.mul_succ,Nat.add_comm]

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
