import Rule30.GridRevisitPhaseForkWakeSubtractInput

/-!
The 44-cell receiver doubles as a clocked register. Every 272 ticks the
same six rays implement another decrement. At these dates only two of
the 44 cells depend on the register value. Replacing exactly those two
bits selects another valid phase of the same computation.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Loop
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open Relay (put)
open LampStop.Octave.Half.Band (Idle)
set_option maxHeartbeats 2000000

def port : Int := -57928
def tickAt (n : Nat) := 55141+272*n
def part (v n : Nat) := (v+1+3*n)%4
def seed (v : Nat) := 603+816*v
def Memory (x : Row) (u v : Nat) := Strip x ray 44 (state (seed v+u))
def Drive (x : Row) (u t : Nat) :=
  Idle (fun i => Table.clock (603+u+i)) x port t
def patch (x : Row) (v : Nat) : Row := fun i =>
  if i<ray then false
  else if i<port then (state (seed v)).testBit (i-ray).toNat
  else x i
def set (x : Row) (n w : Nat) :=
  Subtract.replace x ray (units (part w n/2)) (units (part w n))

variable {x y : Row} {v w n m u t : Nat}

theorem phase (i : Nat) : state (i+1088)=state i := by
  rw [state,state,show (i+1088)%1088=i%1088 by omega]

theorem loaded (x : Row) (v : Nat) : Memory (patch x v) 0 v := by
  intro i l
  rw [patch,if_neg (by omega),if_pos (by unfold ray port;omega),Nat.add_zero,
    show (ray+↑i-ray).toNat=i by omega]

theorem far (x : Row) (v : Nat) (i : Int) (l : port≤i) :
    patch x v i=x i := by
  rw [patch,if_neg (by unfold port at l;unfold ray;omega),if_neg (by omega)]

theorem same (x : Row) (v w : Nat) (i : Int) (l : i<ray ∨ ray+3≤i) :
    patch x v i=patch x w i := by
  rcases l with r|r
  · rw [patch,patch,if_pos r,if_pos r]
  by_cases a : port≤i
  · rw [far _ _ _ a,far _ _ _ a]
  simp only [patch,if_neg (show ¬i<ray by omega),if_pos (show i<port by omega)]
  have g (s : Nat) : state (seed s)=state (seed (s%4)) := by
    rw [state,state,show seed s%1088=seed (s%4)%1088 by unfold seed;omega]
  have e : ∀d : Fin 4, ∀f : Fin 44,3≤f.val →
      (state (seed d.val)).testBit f.val=(state 603).testBit f.val := by decide +kernel
  have z : ∀s,(state (seed s)).testBit (i-ray).toNat=(state 603).testBit (i-ray).toNat := by
    intro s
    rw [g]
    have t : (i-ray).toNat<44 := by unfold port at a;unfold ray;omega
    have l : 3≤(i-ray).toNat := by omega
    exact e ⟨s%4,by omega⟩ ⟨(i-ray).toNat,t⟩ l
  rw [z,z]

theorem Drive.congr (h : Drive x u t) (e : ∀i,port≤i → y i=x i) : Drive y u t := by
  intro r l
  obtain ⟨w,g,v⟩ := h r l
  refine ⟨w,?_,v⟩
  intro i k
  rw [Ruler.same e r _ (by omega)]
  exact g i k

theorem Drive.tail (h : Drive x u t) (l : n≤t) : Drive (frame x n) (u+n) (t-n) := by
  intro i r
  have g := h (n+i) (by omega)
  rw [Ruler.add] at g
  unfold LampStop.Octave.Half.Band.Pair at g ⊢
  simpa only [Nat.add_assoc] using g

theorem Memory.progress (h : Memory x u v) (d : Drive x u t) (l : n≤t) :
    Memory (frame x n) (u+n) v := by
  let b := seed v+u
  have step (i : Nat) :
      state (b+i)<2^44 ∧ eff (state (b+i))=edge (b+i) ∧
      ∀q : Fin 4,eff q.val=Table.clock (603+u+i) →
      tick (2^44*q.val+state (b+i))%2^44=state (b+(i+1)) := by
    have z := stable (b+i)
    rw [Nat.add_assoc b i 1,Table.clock,show (b+i)%68=(603+u+i)%68 by unfold b seed;omega] at z
    exact z
  have r := LampStop.Octave.Half.Band.idle (c:=fun i => edge (b+i))
    (u:=fun i => Table.clock (603+u+i)) (vAt:=fun i => state (b+i)) (j:=port) (t:=n)
    (by decide) step h (fun i z => d i (by omega))
  rw [Memory,←Nat.add_assoc]
  exact r.1

def code (r : Nat) := 0xbeaf9217668 + (units (r/2)).toNat + 4*(units r).toNat

theorem snapshot (v n : Nat) : state (seed v+tickAt n)=code (part v n) := by
  have e : ∀r : Fin 4,state (256+272*((1+3*r.val)%4))=code r.val := by decide +kernel
  have f := e ⟨part v n,by unfold part;omega⟩
  dsimp only at f
  rw [←f,state,state,show (seed v+tickAt n)%1088=(256+272*((1+3*part v n)%4))%1088 by
    unfold seed tickAt part;omega]

private theorem sites (r : Nat) (l : r<4) :
    (code r).testBit 0=units (r/2) ∧ (code r).testBit 1=false ∧
    (code r).testBit 2=units r ∧ (code r).testBit 3=true ∧
    (code r).testBit 4=false ∧ (code r).testBit 5=true ∧
    value (units (r/2)) (units r)=r := by
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem Memory.gate (h : Memory x (tickAt n) v) :
    Gate x ray (units (part v n/2)) (units (part v n)) true := by
  rw [Memory,snapshot] at h
  obtain ⟨a,b,c,d,e,f,_⟩ := sites (part v n) (by unfold part;omega)
  exact ⟨by simpa using (h 0 (by decide)).trans a,(h 2 (by decide)).trans c,
    (h 3 (by decide)).trans d,(h 4 (by decide)).trans e,(h 5 (by decide)).trans f,
    fun _ => (h 1 (by decide)).trans b⟩

theorem Memory.decrement (h : Memory x (tickAt n) v) :
    value (x ray) (x (ray+2))=part v n ∧
    value (frame x 2 ray) (frame x 1 (ray+2))=part v (n+1) := by
  have u := h.gate
  rw [u.1,u.2.1,u.update,(sites (part v n) (by unfold part;omega)).2.2.2.2.2.2]
  exact ⟨rfl,by rw [Bool.toNat_true];unfold part;omega⟩

theorem Memory.edit (h : Memory x (tickAt n) v) (w : Nat) : Memory (set x n w) (tickAt n) w := by
  rw [Memory,snapshot] at h ⊢
  intro i l
  obtain ⟨a,_,b,_⟩ := sites (part w n) (by unfold part;omega)
  rw [set,Subtract.replace,put]
  by_cases q : i=2
  · subst i
    rw [if_pos (by omega)]
    exact b.symm
  rw [if_neg (by omega),put]
  by_cases r : i=0
  · subst i
    rw [if_pos (by omega)]
    exact a.symm
  rw [if_neg (by omega),h i l]
  have e : ∀r : Fin 4,∀i : Fin 44,i.val≠0 → i.val≠2 →
      (code r.val).testBit i.val=(code 0).testBit i.val := by decide +kernel
  exact (e ⟨part v n,by unfold part;omega⟩ ⟨i,l⟩ r q).trans
    (e ⟨part w n,by unfold part;omega⟩ ⟨i,l⟩ r q).symm

theorem set_else (x : Row) (n w : Nat) (i : Int) (l : i≠ray) (r : i≠ray+2) :
    set x n w i=x i := by
  rw [set,Subtract.replace,put,if_neg r,put,if_neg l]

theorem Drive.edit (h : Drive x u t) (n w : Nat) : Drive (set x n w) u t :=
  h.congr (by
    intro i l
    apply set_else <;> unfold port at l <;> unfold ray <;> omega)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Loop
