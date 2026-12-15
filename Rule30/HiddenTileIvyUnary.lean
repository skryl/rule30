import Rule30.HiddenTileIvyCalendar

/-! For tapes consisting only of ones, an ordinary comparison
with the previous trip through the table is an exhaustion test.
The two possible nonempty queues have the same whole waveform. -/
namespace Rule30.HiddenTile.Ivy.Fifo
open CTS (Program)
open Twig (state input)
open Willow (older)

def unary (w : Word) := w=[] ∨ w=[true] ∨ w=[true,true]
def Unary (p : Program) (w : Word) := ∀k,unary (line p w k)
def loss (r : Nat → Row) (p t : Nat) := r (t+period*p) 0≠r t 0
def offset (t : Nat) := t=24483 ∨ t=24517 ∨ t=24616

variable {x : Row} {p : Program} {w u : Word} {k t : Nat}

theorem Unary.fits (g : Unary p w) : Fits p w := by
  intro i
  rcases g i with e|e|e <;> rw [e] <;> rfl

theorem line.done (h : line p w k=[]) (l : k≤t) : line p w t=[] := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction v with
  | zero => exact h
  | succ v ih => rw [←Nat.add_assoc,tick,ih];rfl

theorem unary.compare (a : unary u) (b : unary w) (d : u=[] → w=[]) (t : Nat) :
    differs (input w) (input u) t ↔ offset t ∧ u≠[] ∧ w=[] := by
  have i : input []=0 := rfl
  have j : input [true]=2 := rfl
  have k : input [true,true]=3 := rfl
  have f : older 0=false := rfl
  have g : older 2=true := rfl
  have h : older 3=true := rfl
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    simp [differs,offset,i,j,k,f,g,h,
      show (2:Willow.Slot)≠0 by decide,show (3:Willow.Slot)≠0 by decide] at d ⊢ <;>
    first | contradiction | omega

theorem Loaded.lossAt (g : Loaded x p w) (a : Unary p w) (k : Nat) (l : t<period) :
    loss (run x) p.size (period*k+t) ↔
      offset t ∧ line p w k≠[] ∧ line p w (k+p.size)=[] := by
  rw [loss,Ready.compareClock g (cyclic p) _ _ l,stateAt a.fits,stateAt a.fits]
  exact unary.compare (a k) (a _) (fun h => line.done h (by omega)) t

theorem Loaded.loss (g : Loaded x p w) (a : Unary p w) (t : Nat) :
    Fifo.loss (run x) p.size t ↔
      offset (t%period) ∧ line p w (t/period)≠[] ∧ line p w (t/period+p.size)=[] := by
  have e := g.lossAt a (t/period) (Nat.mod_lt t (by decide))
  rwa [Nat.div_add_mod] at e

theorem Loaded.continuous (g : Loaded x p w) (a : Unary p w)
    (u : ¬Halts CTS.next CTS.halted (CTS.initial p w)) :
    Cyclic (run x) 0 (period*p.size) := by
  intro t _
  apply Decidable.byContradiction
  intro e
  exact u ⟨_,((g.loss a t).mp e).2.2⟩

end Rule30.HiddenTile.Ivy.Fifo
