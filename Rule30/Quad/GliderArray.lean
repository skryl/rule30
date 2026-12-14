import Rule30.Quad.GliderBlocks
import Rule30.Quad.GliderLead

/-! Placement between fixed periodic backgrounds and the complete
invariant for all records still waiting to be visited. -/
namespace Rule30.Quad.Glider.Transfer
open Packet Ruler

def anchor (j : Int) (i : Nat) := j-1020*↑i

def Bank (x : Row) (j : Int) (r : Nat) (f : Program) :=
  ∀ i : Nat,Ready x (anchor j i) (f i) (r+63*i)

def index (j : Int) := (-256-j).toNat/1020

def contents (f : Program) (j : Int) :=
  let i := index j
  (block (f i) (23+63*i)).testBit (j-(anchor (-255) i-1020)).toNat

def line (f : Program) (a b : Bool) (m : Row) : Row := fun j =>
  if j< -255 then contents f j
  else if j<0 then (guide 20).testBit (j+255).toNat
  else if j<510 then (gate a b).testBit j.toNat else Hidden.bank m (j-510)

structure Loaded (x : Row) (f : Program) (a b : Bool) (m : Row) : Prop where
  start : Start x m a b
  leadIn : Has x (-255) 255 (Transfer.guide 20)
  bank : Bank x (-255) 23 f

theorem prepared (f : Program) (a b : Bool) (m : Row) :
    Loaded (line f a b m) f a b m := by
  constructor
  · constructor
    · intro i hi
      rw [line,if_neg (by omega),if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
    intro j hj
    rw [line,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · intro i hi
    rw [line,if_neg (by omega),if_pos (by omega),show ((-255:Int)+↑i+255).toNat=i by omega]
  intro i k hk
  have neg : anchor (-255) i-1020+↑k< -255 := by unfold anchor;omega
  rw [line,if_pos neg,contents,
    show index (anchor (-255) i-1020+↑k)=i by unfold index anchor;omega]
  rw [show (anchor (-255) i-1020+↑k-(anchor (-255) i-1020)).toNat=k by omega]

def empty : Job := ⟨false,false,false⟩
def left := contents (fun _ => empty)

theorem period (j : Int) (h : j< -255) : left (j-46920)=left j := by
  have idx : index (j-46920)=index j+46 := by unfold index;omega
  unfold left contents
  rw [idx]
  dsimp only
  rw [block_eq (r:=23+63*(index j+46)) (s:=23+63*index j) empty (by omega)]
  rw [show j-46920-(anchor (-255) (index j+46)-1020)=
    j-(anchor (-255) (index j)-1020) by unfold anchor;omega]

variable {x m : Row} {j : Int} {r s t : Nat} {f : Program} {a b q : Bool}

theorem tails {n k : Nat} (a b : Bool)
    (low : ∀ i≥n,f i=empty) (high : ∀ i≥(k:Int),m i=false) (j : Int) :
    (j<anchor (-255) n → line f a b m j=left j) ∧
    (510+372*↑k≤j → line f a b m j=Hidden.bank Hidden.blank (j-510)) := by
  constructor
  · intro h
    unfold anchor at h
    rw [line,if_pos (by omega),contents,low (index j) (by unfold index;omega)]
    rfl
  intro h
  rw [line,if_neg (by omega),if_neg (by omega),if_neg (by omega),Hidden.bank,high _ (by omega)]
  rfl

theorem Bank.align (h : Bank x j r f) (eq : r%46=s%46) : Bank x j s f := by
  intro i
  unfold Ready
  rw [block_eq (s:=r+63*i) _ (by rw [Nat.add_mod s,Nat.add_mod r,eq])]
  exact h _

theorem Bank.tick (h : Bank x j r f) (k : Has x j 2 (sync r)) :
    Bank (frame x 1) j (r+1) f := by
  intro i
  rw [show r+1+63*i=r+63*i+1 by omega]
  apply (h i).next
  cases i with
  | zero =>
    rw [show anchor j 0=j by unfold anchor;omega,show r+63*0=r by omega]
    exact k
  | succ i =>
    rw [show anchor j (i+1)=anchor j i-1020 by unfold anchor;omega,
      show r+63*(i+1)=r+63*i+63 by omega]
    exact (h i).edge

theorem Bank.follow (h : Bank x j r f) (k : Clear x j r t) :
    Bank (frame x t) j (r+t) f := by
  induction t with
  | zero => rwa [origin,Nat.add_zero]
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    exact (ih (fun s hs => k s (by omega))).tick (k _ (by omega))

theorem Bank.rest (h : Bank x j 0 f) :
    Bank x (j-1020) 63 (fun i => f (i+1)) := by
  intro i
  rw [show anchor (j-1020) i=anchor j (i+1) by unfold anchor;omega,
    show 63+63*i=0+63*(i+1) by omega]
  exact h (i+1)

theorem Bank.process (h : Bank x j 0 f) (k : Port x j q) :
    Pair x j (f 0) q ∧
    (∀ t≤765,Bank (frame x t) (j-1020) (63+t) (fun i => f (i+1))) ∧
    Port (frame x 765) (j-1020) q := by
  have a := h 0
  rw [show anchor j 0=j by unfold anchor;omega,show 0+63*0=0 by omega] at a
  obtain ⟨b,c,d⟩ := a.process k
  exact ⟨b,fun t ht => h.rest.follow (fun i hi => c i (by omega)),d⟩

theorem Loaded.enter (h : Loaded x f a b m) :
    Port (frame x 391) (-255) (a && b) ∧ Bank (frame x 391) (-255) 0 f := by
  obtain ⟨u,v⟩ := h.start.launch
  have t (i : Nat) (hi : i≤210) : Has (frame x i) (-255) 255 (guide (20+i)) := by
    induction i with
    | zero => rw [origin];exact h.leadIn
    | succ i ih =>
      rw [add,←Nat.add_assoc]
      apply stepGuide (ih (by omega))
      exact u i (by omega)
  have w : Clear x (-255) 23 210 := by
    intro i hi
    rw [show 23+i=3+(20+i) by omega]
    exact guideEdge (t i (by omega))
  have g := t 210 (Nat.le_refl _)
  rw [show guide (20+210)=guide 0 by rfl] at g
  obtain ⟨e,s⟩ := Transfer.enter g v
  have bank : Bank (frame x 210) (-255) 3 f := (h.bank.follow w).align (by decide)
  rw [show 391=210+181 by decide,add]
  exact ⟨s,(bank.follow e).align (by decide)⟩

end Rule30.Quad.Glider.Transfer
