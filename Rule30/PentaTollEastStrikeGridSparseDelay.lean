import Rule30.PentaTollEastStrikeGridSparse

/-! Exact post-drain reporting. A start at time t compares the preceding
slot with the current slot. The full test uses 36 readings. Keeping the
first nine of the old slot and the last nine of the new slot suffices.
The new group is sampled strictly after the queue is empty. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Sparse
open Fifo (held queue release)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def consecutive (x : Row) (t : Nat) :=
  524288≤t ∧ probe x (t-524288) ∧ probe x t

def delayed (x : Row) (t : Nat) :=
  524288≤t ∧ taps x (t-524288) ∧ taps x (t+113211)

theorem shorten {x : Row} {t : Nat} (p : consecutive x t) : delayed x t :=
  ⟨p.1,p.2.1.1,p.2.2.2⟩

variable {x : Row} {t : Nat} {events : Nat → Bool}

theorem separated {a b c : Bool} (z : Zone (run x 69537) a)
    (q : Zone (run (run x 524288) 69537) b)
    (r : Zone (run (run (run x 524288) 524288) 69537) c)
    (u : t<524288) (w : taps x t) (d : taps (run x 524288) (t+113211)) :
    t=70515 ∧ a=true := by
  by_cases e : t<69537
  · have := (primary q (by omega) (by omega) d).1
    omega
  by_cases v : t<182767
  · exact primary z (by omega) v w
  by_cases s : t<505633
  · have h := secondary z (by omega) s w
    have := secondary q (by omega) (by omega) d
    omega
  have g : taps (run (run x 524288) 524288) (t+113211-524288) := by
    rw [←shift,show 524288+(t+113211-524288)=t+113211 by omega]
    exact d
  have := (primary r (by omega) (by omega) g).1
  omega

theorem locateDelayed (h : Tracks x events) (p : delayed x t) :
    ∃k,t=524288*(k+1)+70515 ∧ events k=true := by
  let k := (t-524288)/524288
  let s := (t-524288)%524288
  have a := h k
  have b := h (k+1)
  have c := h (k+1+1)
  rw [run_add] at a
  rw [Nat.mul_succ,run_add,run_add] at b
  rw [Nat.mul_succ,Nat.mul_succ,run_add,run_add,run_add] at c
  obtain ⟨l,w,d⟩ := p
  have g : taps (run x (524288*k)) s := by
    rw [←shift,show 524288*k+s=t-524288 by unfold k s;omega]
    exact w
  have j : taps (run (run x (524288*k)) 524288) (s+113211) := by
    rw [←run_add,←shift,show 524288*k+524288+(s+113211)=t+113211 by unfold k s;omega]
    exact d
  obtain ⟨e,v⟩ := separated a b c (by unfold s;omega) g j
  exact ⟨k,by unfold s at e;unfold k;omega,v⟩

theorem nextEmpty (x : Row) (k : Nat) :
    queue x (k+1)=[] ↔ Fifo.Bell.signal (held x k)=true := by
  have a : ∀i b,Fifo.contents (Fifo.advance i b)=[] ↔ Fifo.Bell.signal i=true :=
    by decide +kernel
  rw [queue,held,a]

theorem fromEmpty (u : List Bool) (t : Nat)
    (h : ∃k,t=524288*k+70515 ∧ queue (Fifo.Bell.install.row u) k=[]) :
    consecutive (Fifo.Bell.install.row u) t := by
  obtain ⟨k,d,q⟩ := h
  cases k with
  | zero => exact False.elim ((by decide : Fifo.contents 3≠[]) q)
  | succ k =>
    have g := (nextEmpty _ _).mp q
    have r := (Fifo.Bell.observe _).2.2.mpr (Or.inr q)
    rw [consecutive,report,report,Fifo.Bell.pulse,Fifo.Bell.pulse]
    exact ⟨by omega,⟨k,by omega,(Fifo.Bell.announced _ _).mp g⟩,
      k+1,d,(Fifo.Bell.announced _ _).mp r⟩

/-- The first report is 70515 ticks into the first empty slot.
There are no reports on a nonempty queue, including a terminal zero. -/
theorem afterEmpty (u : List Bool) (t : Nat) :
    delayed (Fifo.Bell.install.row u) t ↔
      ∃k,t=524288*k+70515 ∧ queue (Fifo.Bell.install.row u) k=[] := by
  constructor
  · intro h
    obtain ⟨k,d,v⟩ := locateDelayed (bell u) h
    exact ⟨k+1,d,(nextEmpty _ _).mpr v⟩
  exact fun h => shorten (fromEmpty u t h)

theorem both (u : List Bool) (t : Nat) :
    consecutive (Fifo.Bell.install.row u) t ↔ delayed (Fifo.Bell.install.row u) t :=
  ⟨shorten,fun h => fromEmpty u t ((afterEmpty u t).mp h)⟩

theorem firstEmpty (u : List Bool) (k : Nat)
    (q : queue (Fifo.Bell.install.row u) k=[])
    (l : ∀j,j<k → queue (Fifo.Bell.install.row u) j≠[]) :
    delayed (Fifo.Bell.install.row u) (524288*k+70515) ∧
      ∀t,t<524288*k+70515 → ¬delayed (Fifo.Bell.install.row u) t := by
  refine ⟨(afterEmpty u _).mpr ⟨k,rfl,q⟩,?_⟩
  intro t b p
  obtain ⟨j,d,r⟩ := (afterEmpty u t).mp p
  exact l j (by omega) r

theorem lateAfterEmpty (u : List Bool) :
    (∃k,queue (Fifo.Bell.install.row u) k=[]) ↔
    ∃s,∀t,s≤t → ∃v,t≤v ∧ v<t+524288 ∧ delayed (Fifo.Bell.install.row u) v := by
  constructor
  · intro h
    obtain ⟨n,g⟩ := (Fifo.termination _).mp h
    have r := (Fifo.drained _ g).2
    refine ⟨524288*(2*n+3),fun t d => ?_⟩
    let k := (t+453772)/524288
    exact ⟨524288*k+70515,by unfold k;omega,by unfold k;omega,
      (afterEmpty u _).mpr ⟨k,rfl,r k (by unfold k;omega)⟩⟩
  rintro ⟨s,p⟩
  obtain ⟨v,_,_,m⟩ := p s (Nat.le_refl _)
  obtain ⟨k,_,q⟩ := (afterEmpty u v).mp m
  exact ⟨k,q⟩

end Rule30.Penta.Toll.East.StrikeGrid.Sparse
