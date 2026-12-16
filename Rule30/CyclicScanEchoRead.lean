import Rule30.CyclicScanEchoWrite

/-! Raw single-column reads of both generations. A high occupancy
bit is also a data cell. In the first scan it is the first letter.
Later it is the first or last letter, depending on the source phase. -/
namespace Rule30.CyclicScan.Echo
open HiddenTile Ruler
set_option Elab.async false

def dataAt (x : Row) (j : Int) :=
  (if x j then [x j,x (j+1)] else [])++
    (if x (j-935+2) then [x (j-935),x (j-935+1)] else [])
def blockAt (e : Bool) (x : Row) (j : Int) :=
  if x j then
    if e then [x (j-3),x (j-2),x (j-1),x j] else [x j,x (j+1),x (j+2),x (j+3)]
  else []
def initialDates (y : Motion) (j : Int) (t : Nat) :=
  (if y t j then [t,t+1] else [])++
    (if y (t+935) (j+2) then [t+935,t+940] else [])
def blockDates (e : Bool) (y : Motion) (j : Int) (t : Nat) :=
  if y t j then
    if e then [t+1,t+6,t+7,t+8] else [t,t+2,t+6,t+9]
  else []
def observe (y : Motion) (j : Int) (t : Nat) := y t j

variable {x : Row} {y : Motion} {j : Int} {s t : Nat} {p : Pair}

theorem Data.read (h : Data x j p) : dataAt x j=emit p := by
  rw [dataAt,h.1.1,h.1.2.1,h.2.2.2,h.2.1,h.2.2.1]
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem Copy.read (e : Bool) (h : Copy x j p.1) : blockAt e x j=result e p := by
  rw [blockAt,h.1,h.2.1,h.2.2.1,h.2.2.2.1,result]
  split
  next v =>
    obtain ⟨a,b,c⟩ := h.2.2.2.2 v
    rw [a,b,c,v];cases e <;> rfl
  rfl

theorem Reaction.first (h : Reaction y j t p) :
    (initialDates y j t).map (observe y j)=emit p := by
  obtain ⟨a,b,_,c,d⟩ := h
  rw [initialDates,a.1,c.2.2,List.map_append]
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> simp [observe,a.1,b,c.1,d,emit,CyclicBank.act]

theorem Reaction.output (e : Bool) (h : Reaction y j t p) :
    blockAt e (y (t+2)) (j+2)=result e p := h.2.2.1.read e

private theorem bits :
    (stamp true 13).testBit 249=false ∧ (stamp true 14).testBit 248=true ∧
    (stamp true 1).testBit 244=false ∧ (stamp true 2).testBit 243=true ∧
    (stamp true 3).testBit 242=true ∧ (stamp true 4).testBit 241=false := by
  decide +kernel

theorem Record.serial (h : Record y j s p) (l : t+9≤s) (q : t%17=12) (e : Bool) :
    (blockDates e y (j+↑t) t).map (observe y (j+↑t))=result e p := by
  have a := h.copy t (by omega) q
  rw [blockDates,a.1,result]
  split
  next f =>
    have cell (d r : Nat) (b : Bool) (m : (t+d)%17=r%17) (n : d≤9)
        (v : (stamp true r).testBit (250-d)=b) : observe y (j+↑t) (t+d)=b := by
      have u := (h (t+d) r (by omega) m).1 (250-d) (by omega)
      rw [f] at u
      unfold observe
      exact Eq.trans (congrArg _ (by omega)) (u.trans v)
    obtain ⟨u,v,w,a1,b,c⟩ := bits
    cases e
    · change [observe y _ t,observe y _ (t+2),observe y _ (t+6),observe y _ (t+9)]=_
      rw [show observe y (j+↑t) t=true from a.1.trans f,
        cell 2 14 _ (by omega) (by decide) v,cell 6 1 _ (by omega) (by decide) w,
        cell 9 4 _ (by omega) (by decide) c]
      rfl
    change [observe y _ (t+1),observe y _ (t+6),observe y _ (t+7),observe y _ (t+8)]=_
    rw [cell 1 13 _ (by omega) (by decide) u,cell 6 1 _ (by omega) (by decide) w,
      cell 7 2 _ (by omega) (by decide) a1,cell 8 3 _ (by omega) (by decide) b]
    rfl
  rfl

theorem Record.first (h : Record y j s p) (l : t+940≤s) (q : t%17=10) (e : Bool) :
    (initialDates y (j+↑t) t).map (observe y (j+↑t))=emit p ∧
    blockAt e (y (t+2)) (j+↑t+2)=result e p := by
  have v := h.sent t l q
  exact ⟨v.first,v.output e⟩

end Rule30.CyclicScan.Echo
