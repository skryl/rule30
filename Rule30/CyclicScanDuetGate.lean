import Rule30.CyclicScanVoteChain

/-! One physical site receives the pin after two ticks, resets and then
receives the exclusive-or with an independent eastern input. Every higher
cell is free and all lower data survive in a preloaded continuation. -/
namespace Rule30.CyclicScan.Duet
open HiddenTile Ruler
set_option Elab.async false

abbrev Entry := Vote.Ready
def word (b e : Bool) (u : Nat) := 24652+128*b.toNat+65536*e.toNat+131072*u
def drive (t : Nat) := Vote.evolve 24652 t%4
def lay (j : Int) (b : Bool) (y : Row) : Row := fun i =>
  if i<j-16 then Restart.under drive (j-7) 9 y i
  else (word b false 0).testBit (i-(j-16)).toNat

def column (b e : Bool) : Nat :=
  (if b then 244 else 200)+512*(e ^^ b).toNat

theorem pins : ∀ b e : Bool, ∀ u : Fin 4, let q := word b e u.val
    q.testBit 7=b ∧ q.testBit 15=false ∧ q.testBit 16=e ∧
    q.testBit 17=u.val.testBit 0 ∧ q.testBit 18=u.val.testBit 1 ∧
    (∀ i : Fin 15, q.testBit i.val=(word b false 0).testBit i.val) := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem checked : ∀ b e : Bool, ∀ u : Fin 4, let q := word b e u.val
    (∀ t : Fin 9, Vote.evolve q t.val % 4=drive t.val) ∧
    (∀ t : Fin 10, (Vote.evolve q t.val).testBit (9-t.val)=(column b e).testBit t.val) :=
  by decide +kernel

theorem low (j : Int) (b : Bool) (y : Row) : lay j b y (j-1)=false := by
  rw [lay,if_neg (by omega),show (j-1-(j-16)).toNat=15 by omega]
  exact (pins b false 0).2.1

theorem high (j : Int) (b : Bool) (y : Row) : lay j b y (j-2)=true := by
  rw [lay,if_neg (by omega),show (j-2-(j-16)).toNat=14 by omega]
  cases b <;> decide

variable {x y : Row} {j : Int} {b e : Bool}

def tail (x : Row) (j : Int) : Fin 4 :=
  ⟨(x (j+1)).toNat+2*(x (j+2)).toNat,by cases x (j+1) <;> cases x (j+2) <;> decide⟩

theorem Entry.strip (h : Entry x j (lay j b y) e) :
    Strip x (j-16) 19 (word b e (tail x j).val) := by
  intro i l
  have a := pins b e (tail x j)
  by_cases d : i<15
  · rw [h.1 _ (by omega),lay,if_neg (by omega),show (j-16+↑i-(j-16)).toNat=i by omega]
    exact (a.2.2.2.2.2 ⟨i,d⟩).symm
  rcases show i=15 ∨ i=16 ∨ i=17 ∨ i=18 by omega with rfl|rfl|rfl|rfl
  · rw [show j-16+↑(15:Nat)=j-1 by omega,h.2.1,a.2.1]
  · rw [show j-16+↑(16:Nat)=j by omega,h.2.2,a.2.2.1]
  · rw [show j-16+↑(17:Nat)=j+1 by omega,a.2.2.2.1,tail]
    dsimp only
    cases x (j+1) <;> cases x (j+2) <;> decide
  rw [show j-16+↑(18:Nat)=j+2 by omega,a.2.2.2.2.1,tail]
  dsimp only
  cases x (j+1) <;> cases x (j+2) <;> decide

theorem Entry.pin (h : Entry x j (lay j b y) e) : x (j-9)=b := by
  rw [show j-9=j-16+↑(7:Nat) by omega,h.strip _ (by decide),(pins _ _ _).1]

theorem Entry.trace (h : Entry x j (lay j b y) e) (t : Nat) :
    Strip (frame x t) (j-16) (19-2*t) (Vote.evolve (word b e (tail x j).val) t) := by
  induction t with
  | zero => rw [origin];exact h.strip
  | succ t ih =>
    rw [show 19-2*(t+1)=19-2*t-2 by omega]
    exact ih.next

theorem Entry.column (h : Entry x j (lay j b y) e) (t : Nat) (l : t≤9) :
    run x t (j-7)=(Duet.column b e).testBit t := by
  rw [←(checked b e (tail x j)).2 ⟨t,by omega⟩]
  change run x t (j-7)=(Vote.evolve _ t).testBit (9-t)
  rw [←h.trace t (9-t) (by omega),frame]
  congr 1
  omega

theorem Entry.next (h : Entry x j (lay j b y) e) (r : y (j-7-1)=false) :
    Entry (run x 9) (j-7) y (e ^^ b) := by
  have w : ∀ i<j-7, run x 9 i=y i := by
    apply Restart.realized (j:=j-7) (t:=0) (d:=9) (c:=drive)
    · intro i l
      rw [run,h.1 _ (by omega),lay,if_pos (by omega)]
    intro t l
    rw [show j-7-↑(9:Nat)-↑(0:Nat)=j-16 by omega,Nat.zero_add]
    exact (h.trace t).trim (by omega) ((checked b e (tail x j)).1 ⟨t,l⟩)
  refine ⟨fun _ l => w _ (by omega),(w _ (by omega)).trans r,?_⟩
  rw [h.column 9 (by decide)]
  cases e <;> cases b <;> decide

end Rule30.CyclicScan.Duet
