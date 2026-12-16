import Rule30.PentaTollEastStrikeGridFifoAnchor

/-! A finite list of arbitrary slot instructions followed by the protected
periodic field. The initial east carries a single rightmost one at site 8
to identify elapsed time. This marker has no role in the alarm. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Spool
open Routing.Op (LeftEq)
open Two.Feedback.Five (Held packet)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

def limit (n : Nat) := 7*(n/7+1)

def roll {α : Type} (c : Controller α) (p : Nat → α) (k : Nat) : Nat → Row
  | 0 => Anchor.stock
  | d+1 => c.load (p k) (roll c p (k+1) d)

def plant (s : Quint.Label) (y : Row) : Row := fun i =>
  if i<0 then y i else if i<8 then (packet s).testBit i.toNat else decide (i=8)

structure Job (α : Type) where
  c : Controller α
  plan : Nat → α
  state : Nat → Quint.Label
  report : Nat → Bool
  size : Nat

namespace Job
variable {α : Type} (j : Job α)

def stock (k : Nat) := roll j.c j.plan k (j.size-k)
def row := plant (j.state 0) (j.stock 0)
def date := 524288*j.size
def slot (k : Nat) := run j.row (524288*k)

def Valid := ∀k,k<j.size → ∀{x y},Held x (j.c.load (j.plan k) y) (j.state k) →
    Stem.Cycle x y (j.state (k+1)) (j.report k) ∧
      (j.report k=true → Plate.Ready (run x 69537))

theorem seed : Held j.row (j.stock 0) (j.state 0) := by
  constructor
  · intro i l
    rw [row,plant,if_pos l]
  intro i l
  simp only [row,plant,Int.zero_add,if_neg (by omega : ¬(i:Int)<0),
    if_pos (by omega : (i:Int)<8),Int.toNat_ofNat]

theorem east (i : Int) (l : 8≤i) : j.row i=decide (i=8) := by
  rw [row,plant,if_neg (by omega),if_neg (by omega)]

theorem next (k : Nat) : run (j.slot k) 524288=j.slot (k+1) := by
  rw [slot,slot,←run_add,Nat.mul_succ]

variable {j} {k : Nat}

theorem Valid.ready (v : j.Valid) (l : k<j.size) (a : Held (j.slot k) (j.stock k) (j.state k)) :
    Stem.Cycle (j.slot k) (j.stock (k+1)) (j.state (k+1)) (j.report k) ∧
      (j.report k=true → Plate.Ready (run (j.slot k) 69537)) := by
  rw [stock,show j.size-k=j.size-(k+1)+1 by omega,roll] at a
  exact v k l a

theorem Valid.runs (v : j.Valid) (l : k≤j.size) : Held (j.slot k) (j.stock k) (j.state k) := by
  induction k with
  | zero => exact j.seed
  | succ k ih =>
    have h := (v.ready l (ih (by omega))).1.next
    rwa [next] at h

theorem Valid.each (v : j.Valid) (l : k<j.size) :
    Stem.Cycle (j.slot k) (j.stock (k+1)) (j.state (k+1)) (j.report k) ∧
      (j.report k=true → Plate.Ready (run (j.slot k) 69537)) :=
  v.ready l (v.runs (by omega))

theorem Valid.done (v : j.Valid) : LeftEq (run j.row j.date) Anchor.stock := by
  have h := (v.runs (Nat.le_refl _)).base
  rwa [stock,Nat.sub_self,roll] at h

theorem Valid.exact (v : j.Valid) (t : Nat) :
    Plate.alarm.fires (run j.row t) ↔ ∃k,k<j.size ∧ t=524288*k+69537 ∧ j.report k=true := by
  constructor
  · intro h
    obtain ⟨k,l,e,b⟩ := Anchor.locate (events:=j.report)
      (fun k l => (v.each l).1.sparse) v.done (Plate.future h)
    exact ⟨k,l,by omega,b⟩
  rintro ⟨k,l,rfl,b⟩
  obtain ⟨w,h⟩ := v.each l
  rw [run_add]
  apply Plate.fires (h b)
  rw [←run_add]
  exact w.contact.trans b

theorem Valid.terminal (v : j.Valid) (l : j.size≤k) : j.slot k (-1)=true := by
  have h := Anchor.high v.done (k-j.size)
  rwa [←run_add,date,show 524288*j.size+524288*(k-j.size)=524288*k by omega] at h

end Job

variable {α : Type}
def code (f : List Bool → Job α) :=
  Anchor.encode (fun w => (f w).row) (fun w => (f w).date) (fun _ => 9)

theorem installed {f : List Bool → Job α} (w : List Bool)
    (v : (f w).Valid) (a : (f w).size%7=0) : (code f).row w=(f w).row := by
  apply Anchor.installed w v.done
  · change (f w).date%14=0
    rw [Job.date]
    omega
  intro i l
  change (9:Int)≤i at l
  rw [Job.east _ _ (by omega)]
  simp [show i≠8 by omega]

theorem enough (n : Nat) : n<limit n ∧ limit n≤n+7 ∧ limit n%7=0 := by
  unfold limit
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Spool
