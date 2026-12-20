import Rule30.BobbinLogicReturnArray

/-! One extra high selects any of n+1 independent continuations.
The n+1 port offsets from the rear are independent of the destinations.
Every unmodified page returns in full every two sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return
open HiddenTile.Ivy.Fifo (Word line)
open Energy (literal)
set_option Elab.async false

def base (f : Table) (n : Nat) := literal 0 (disk f n)
def portLeft (f : Table) (n k : Nat) := literal 0 (prefixAt f n k).dropLast ++ [true,false,false]
def portRight (n k : Nat) := false :: literal 0 (after n k)
def launch (f : Table) (n k : Nat) (b : Bool) := portLeft f n k ++ b :: portRight n k
def address (n k : Nat) := (portRight n k).length+1

theorem lastSlot (f : Table) (n k : Nat) :
    (prefixAt f n k).dropLast++[0]=prefixAt f n k := by
  have h : ∃u,prefixAt f n k=u++[0] := by
    cases k with
    | zero =>
      rw [prefixAt,cells,List.append_nil,root]
      exact ⟨packet (decoder n f) []++[0,0,0,0],by rw [List.append_assoc];rfl⟩
    | succ k =>
      rw [prefixAt,cells,←List.append_assoc]
      exact ⟨_++[0,0,0,0],by rw [List.append_assoc _ [0,0,0,0]];rfl⟩
  obtain ⟨u,e⟩ := h
  rw [e,List.dropLast_concat]

variable {i k n : Nat}

theorem plain (f : Table) (e : k≤n) : launch f n k false=base f n := by
  have p := lastSlot f n k
  rw [launch,portLeft,portRight,base,partition f e]
  conv => rhs; rw [←p]
  simp only [Energy.literal,List.flatMap_append,List.replicate,show (0 : Digit).val=0 by rfl,
    List.append_nil,List.append_assoc]
  rfl

theorem marked (f : Table) (n k : Nat) :
    scan 0 (launch f n k true)=⟨0,chosen f n k⟩ := by
  have e : launch f n k true =
      literal 0 (prefixAt f n k).dropLast ++
        ([true,false,false,true,false] ++ literal 0 (after n k)) := by
    rw [launch,portLeft,portRight,List.append_assoc]
    rfl
  rw [e,scan.append,Energy.install]
  change pre _ (scan 0 _)=_
  rw [scan.append,show scan 0 [true,false,false,true,false]=⟨0,[0,3]⟩ by rfl]
  change pre _ (pre _ (scan 0 (literal 0 _)))=_
  rw [Energy.install,chosen]
  conv => rhs; rw [←lastSlot f n k]
  simp [pre,List.append_assoc]

theorem independent (n k : Nat) : address n k=5*(after n k).length+2 := by
  rw [address,portRight,List.length_cons,Energy.size]
  rfl

theorem cells.min (i n : Nat) : 5*n≤(cells i n).length := by
  induction n generalizing i with
  | zero => omega
  | succ n h =>
    rw [cells,List.length_append,List.length_append,show header.length=5 by rfl]
    have a := h (i+1)
    omega

theorem ordered (l : i<k) (b : k≤n) : address n k<address n i := by
  have d := cells.join 0 (n-k) (k-i)
  rw [show n-k+(k-i)=n-i by omega,Nat.zero_add] at d
  rw [independent,independent,after,after,d,List.length_append]
  have a := cells.min (n-k) (k-i)
  omega

theorem recurring (f : Table) (n t : Nat) :
    line source (base f n) (stamp (base f n) (2*t))=base f n ∧
      phase (stamp (base f n) (2*t))=0 := (disk.idle _ _).returns _

theorem forever (f : Table) (n t : Nat) : line source (base f n) t≠[] := by
  intro h
  obtain ⟨r,e⟩ := (Fifo.halt _).mp ⟨t,h⟩
  have g (j : Nat) : (turns (scan 0 (base f n)) (r+j)).ones=[] := by
    induction j with
    | zero => exact e
    | succ j ih => rw [Nat.add_succ,turns,turn,ih,send.nil]
  have a := g r
  rw [←Fifo.exact,←Nat.two_mul,read,(recurring f n r).1,(recurring f n r).2,
    base,Energy.install] at a
  simp [disk,root,header] at a

theorem action (f : Table) (e : k≤n) :
    turns (scan 0 (launch f n k true)) (delay n)=f k := by
  rw [marked,dispatch _ e]

theorem follow (f : Table) (e : k≤n) (j : Nat) :
    let w := launch f n k true
    read w (stamp w (delay n+j))=turns (f k) j ∧
    line source w (stamp w (delay n+j+1))=children (turns (f k) j).ones := by
  dsimp only
  rw [stamp,produced,Fifo.exact,turns.add,action _ e]
  exact ⟨rfl,rfl⟩

theorem exhausted (f : Table) (e : k≤n) :
    (∃t,line source (launch f n k true) t=[]) ↔ drains (f k) := by
  rw [Fifo.halt,Depth.drop _ (delay n),action _ e]

end Rule30.ForwardLoom.Bobbin.Fifo.Return
