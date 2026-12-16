import Rule30.QueueDialWidth
import Rule30.WatchHeadCanalEdgeTap
import Rule30.WatchHeadCanalCompareCone

/-!
A phase-six Canal station reacts to a single high at its sixth
eastern cell. Every sufficiently deep address of one running
Binary clock passes this opening. This section treats diagnostic
changes on that common reference orbit. The dates here are not
assumed to be genuine command times.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Crossing
open Tower.Sentry.Canal
open Tower.Sentry.Canal.Edge (reference source block)
open Ruler (frame)

variable {x : Row} {b : Int}

theorem resting (h : Lower x (b+82) 4) : x (b+6)=false := by
  rw [show b+6=b+82-↑(76:Nat) by omega,h]
  decide +kernel

theorem gate (h : Lower x (b+82) 4) (n : Nat) :
    let y := Tower.trial x (b+6) true
    First y (b-41*↑n) (31+129*n) ∧
    Tower.Sentry.Canal.Pulse (run y (31+129*n)) (b-41*↑n) := by
  let y := Tower.trial x (b+6) true
  let z := 0x10de7ede71bc
  have q : Compare.Agree (lay b 6 z) y (b+47) := by
    intro i l
    by_cases a : i≤b
    · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=b-↑j := ⟨(b-i).toNat,by omega⟩
      have w := h.west.west
      rw [show b+82-41-41=b by omega] at w
      rw [lower]
      dsimp only [y,Tower.trial]
      rw [if_neg (by omega),w]
    have u : ∀i:Fin 47, z.testBit i.val =
        if i.val=5 then true else Tower.Sentry.Canal.ground 4 (81-i.val) := by
      decide +kernel
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=b+1+↑j := ⟨(i-b-1).toNat,by omega⟩
    rw [Tower.Sentry.Canal.upper]
    dsimp only [y,Tower.trial]
    have f := u ⟨j,by omega⟩
    dsimp only at f
    simp only [f,show b+1+↑j=b+6 ↔ j=5 by omega]
    rw [show b+1+↑j=b+82-↑(81-j:Nat) by omega,h]
  obtain ⟨a,p⟩ := Tower.Sentry.Canal.signal (z:=z) (k:=31) (t:=6) (by decide +kernel) b
  exact deliver (q.quiet a (by omega)) (p.copy (fun i l => q.after _ _ (by omega))) n

/-- The original Edge reference row also loads the Dial appendant
at its rightmost one. It supports indefinitely many real writes. -/
def liveClock : Fast.Clock :=
  { reference with
    d := 15
    E := Binary.age 0 (tape true)
    B := fun j => reference.B j+3
    H := fun i hi => reference.H i (by change 12≤i;omega)
    L := by
      intro j
      change frame reference.x (reference.P*2^j) (15-↑(reference.B j+3:Nat)) ≠
        reference.x (15-↑(reference.B j+3:Nat))
      rw [show (15:Int)-↑(reference.B j+3:Nat)=reference.d-↑(reference.B j) by
        change _=(12:Int)-↑(reference.B j);omega]
      exact reference.L _ }

theorem realProgram : Binary.Loaded liveClock program := by
  have e : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (23992:Nat).testBit (14+i.val))=Fast.raw program := by decide +kernel
  apply Eq.trans _ e
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←Tower.Sentry.Canal.Edge.sourceTop]
  change source (15+↑i.val)=_
  congr 1
  omega

theorem running (i : Nat) :
    let t := elapsed true i
    Binary.State liveClock (current true i) t ∧
    Binary.parse liveClock 2 (liveClock.row t) i (current true i).tape=true ∧
    ∃ k,0<k ∧ (∀d,Binary.Move liveClock [2,0] (liveClock.row t) d ↔ d=k) ∧
      t+k=elapsed true (i+1) ∧ Binary.State liveClock (CTS.next (current true i)) (t+k) :=
  Binary.move realProgram rfl (continuingLive _)

def offset (j : Nat) := (-liveClock.tap j).toNat
def link (j : Nat) := 2+(offset j+6)%13
def base (j : Nat) := (-41:Int)*↑(link j)
def time (j : Nat) := offset j+6-41*link j
def pin (j : Nat) := liveClock.tap j+↑(time j)
def delay (j : Nat) := 31+129*(14-link j)

variable (j : Nat)

theorem range : 2≤link j ∧ link j≤14 ∧ 31≤delay j ∧ delay j≤1579 := by
  unfold delay link
  omega

theorem address : liveClock.tap j=reference.tap j :=
  (liveClock.change j).unique (reference.change j)

private theorem rankBound : liveClock.tap j≤12-↑j := by
  rw [address]
  induction j with
  | zero => rw [Fast.Clock.tap,show reference.d=12 from rfl];omega
  | succ j ih => have := reference.decrease j;omega

theorem position (l : 580≤j) :
    pin j=base j+6 ∧ j≤time j+580 ∧ (8+time j+link j)%13=6 := by
  have p := rankBound j
  unfold pin time base link offset
  omega

private theorem medium (s n : Nat) : Lower (run source s) (-41*↑n) (8+s+n) := by
  induction n with
  | zero => simpa using block s
  | succ n ih =>
    rw [show (-41:Int)*↑(n+1:Nat)= -41*↑n-41 by omega]
    exact ih.west

theorem ready (l : 580≤j) : Lower (run source (time j)) (base j+82) 4 := by
  have r := (range j).1
  have e := (position j l).2.2
  rw [show base j+82= -41*↑(link j-2:Nat) by unfold base;omega]
  exact (medium _ _).phase (by omega)

theorem quiet (t : Nat) : ¬hit (run liveClock.x t) (-574) :=
  Tower.Sentry.Canal.Edge.safe.forever 14 t

def switched (j : Nat) := Tower.trial (run liveClock.x (time j)) (pin j) true

theorem allRanks (l : 580≤j) :
    run liveClock.x (time j) (pin j)=false ∧
    First (switched j) (-574) (delay j) ∧
    Tower.Sentry.Canal.Pulse (run (switched j) (delay j)) (-574) := by
  have q := gate (ready j l) (14-link j)
  have a := range j
  rw [show base j-41*↑(14-link j:Nat)= -574 by unfold base;omega] at q
  rw [switched,(position j l).1]
  exact ⟨resting (ready j l),q⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Crossing
