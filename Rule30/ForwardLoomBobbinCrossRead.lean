import Rule30.ForwardLoomBobbinCrossDecode

/-! Every operand and its complement reach the actual binary queue
head at fixed dates. The row contents do not enter those dates. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Cross
open HiddenTile.Ivy.Fifo (Word line)
open Release (raw wing change)
set_option Elab.async false

def lead (n m : Nat) (u : Tape) (l : Row) :=
  let p := change (n-m) false
  wing n 1 m ++ raw (front u p ++ deck p (row m l))

def offset (n m : Nat) (u : Tape) (j : Nat) :=
  (wing n 1 m).length+5*(u.length+2+10*j)

def command (n m : Nat) (s t : State) (k j : Nat) :=
  let u := decoder.program s t
  Release.date n (width u k) m + offset n m u j

theorem leadSize (n m : Nat) (u : Tape) (l : Row) :
    (lead n m u l).length=offset n m u l.length := by
  rw [lead,List.length_append,Release.size,List.length_append,deckLength,
    front,List.length_map,List.length_append,row,List.length_map]
  rfl

theorem layout (n m : Nat) (u : Tape) (l r : Row) (x : Pair) :
    ∃z,page n m u (row m (l++x::r))=lead n m u l ++
      (raw (term (change (n-m) false) (update m x)) ++ z) := by
  let p := change (n-m) false
  refine ⟨raw (deck p (row m r)++last p) ++ wing n 4 m,?_⟩
  simp only [page,Release.frame,card,lead,raw,deck,row,p,List.map_append,List.map_cons,
    List.flatMap_append,List.flatMap_cons,List.append_assoc]

theorem bits (x : Pair) (p : Bool) :
    let q := raw (term p x)
    q[2]?=some x.1 ∧ q[7]?=some x.2 ∧ q[27]?=some (!x.1) ∧ q[32]?=some (!x.2) := by
  rcases x with ⟨a,b⟩
  decide +revert +kernel

theorem reads (n m : Nat) (s t : State) (l r : Row) (x : Pair) (h : m≤n) :
    let xs := l++x::r
    let w := seed n s t xs
    let d := command n m s t xs.length l.length
    let y := update m x
    phase d=0 ∧
    (line source w (d+2)).head?=some y.1 ∧ (line source w (d+7)).head?=some y.2 ∧
    (line source w (d+27)).head?=some (!y.1) ∧ (line source w (d+32)).head?=some (!y.2) := by
  let xs := l++x::r
  let u := decoder.program s t
  let p := change (n-m) false
  let d := command n m s t xs.length l.length
  let q := raw (term p (update m x))
  obtain ⟨_,f,g⟩ := generated n m s t (l++x::r) h
  obtain ⟨z,e⟩ := layout n m u l r x
  have a := sweep (g.trans e)
  rw [leadSize,List.append_assoc] at a
  have atSite (i : Nat) (b : i<50) :
      (line source (seed n s t xs) (d+i)).head?=q[i]? := by
    have c : i<q.length := by rw [Release.size];exact b
    exact (Gear.peek a i (by
      rw [List.length_append]
      exact Nat.lt_of_lt_of_le c (Nat.le_add_right ..))).trans (List.getElem?_append_left c)
  have y := scan.write (Release.date n (width u xs.length) m) (lead n m u l)
  rw [f,leadSize] at y
  refine ⟨y.symm.trans ?_,?_⟩
  · rw [lead,scan.append,(Release.schedule n 1 m h).1,Release.scanned]
    rfl
  rw [atSite 2 (by decide),atSite 7 (by decide),atSite 27 (by decide),atSite 32 (by decide)]
  exact bits _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Cross
