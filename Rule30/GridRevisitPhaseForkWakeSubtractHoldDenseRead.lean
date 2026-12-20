import Rule30.GridRevisitPhaseForkWakeSubtractHoldLift
import Rule30.GridRevisitPhaseForkWakeSubtractStream

/-!
The short-clock version tests the actual generated charge. The
same trace still distinguishes every residue of the charge. The
observation moves one cell left each tick starting at launch.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Dense
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open Ruler (frame)
open Loop (port)
open TrackSpool.Quotient.Delay hiding blank
set_option maxRecDepth 4500
set_option maxHeartbeats 4000000

def trace (x : Row) (j : Int) (t k u : Nat) : Digit :=
  let r := pivot j+↑(arrival t k)-↑u
  (run x (arrival t k+u) r,run x (arrival t k+u) (r+1))
def value (x : Row) (j : Int) (t k : Nat) (c : Bool) (m : Nat) :=
  let raw := fun i => Lane.sense (trace x j t k (i/2+1)) i
  (135*counter.decode (lens c 1) raw m)%2^m
def Break (x : Row) (j : Int) (t k u : Nat) :=
  trace x j t k (u+1)≠trace x j t k u

variable {x : Row} {j : Int} {t k i m : Nat} {c : Bool}

theorem Ready.matching (h : Ready x j t k c) {n a b : Nat} (l : 135*a=k+2^n*b)
    (u : Nat) (f : 2*u≤n) : trace x j t k u=live a c u := by
  let v := arrival t k
  let r := pivot j-port
  let y := frame x v
  have e (s : Int) (lo : port-↑n≤s) (hi : s≤port+1) :
      y (s+r)=row a c s := by
    by_cases d : s<port
    · have z := agree l (port-1-s).toNat (by omega)
      rw [←h.launch.1,←west _ c,Time.west,Time.west,
        show port-1-↑(port-1-s).toNat=s by omega,
        show pivot j-1-↑(port-1-s).toNat=s+r by unfold r;omega] at z
      exact z.symm
    have s' : HiddenTile.Strip (row a c) port 6 (First.pad.out c) := (ready a c).launch.2
    have z := (h.launch.2 (s-port).toNat (by omega)).trans (s' _ (by omega)).symm
    rw [show port+↑(s-port).toNat=s by omega,
      show pivot j+↑(s-port).toNat=s+r by unfold r;omega] at z
    exact z
  have q (s : Int) (lo : port-↑n≤s-↑u) (hi : s+↑u≤port+1) :
      run x (v+u) (s+r+↑v)=run (row a c) u s := by
    rw [←later,←Stream.shift]
    exact light_cone (fun w a b=>e w (by omega) (by omega))
  rw [trace,live,readAt]
  rw [←q _ (by omega) (by omega),←q _ (by omega) (by omega)]
  unfold r v
  congr 2 <;> omega

theorem Ready.hold (h : Ready x j t 0 c) (u : Nat) : trace x j t 0 u=(false,c) := by
  rw [h.matching (n:=2*u) (a:=0) (b:=0) (by simp) u (by omega),Hold.hold]

theorem Ready.held (h : Ready x j t (offset i m) c) (u : Nat) (l : u≤stamp i) :
    trace x j t (offset i m) u=(false,c) := by
  obtain ⟨a,b,r⟩ := rank i m (2*u)
  rw [h.matching r u (by omega),Hold.held _ _ _ _ l]

theorem Ready.first (h : Ready x j t (offset i m) c) :
    Break x j t (offset i m) (stamp i) ∧
    ∀u,u<stamp i → ¬Break x j t (offset i m) u := by
  constructor
  · obtain ⟨a,b,r⟩ := rank i m (2*(stamp i+1))
    rw [Break,h.matching r _ (by omega),h.matching r _ (by omega)]
    exact (Hold.first i a c).1
  intro u l
  rw [Break,h.held _ l,h.held _ (by omega)]
  simp

theorem Ready.detect (h : Ready x j t k c) : (∃u,Break x j t k u) ↔ 0<k := by
  constructor
  · rintro ⟨u,f⟩
    by_cases e : 0<k
    · exact e
    rw [show k=0 by omega] at h f
    rw [Break,h.hold,h.hold] at f
    exact False.elim (f rfl)
  intro l
  obtain ⟨a,b,rfl⟩ := Hold.factor k l
  exact ⟨_,h.first.1⟩

theorem Ready.even (h : Ready x j t (offset i m) c) (l : counter.tap i%2=0) :
    (trace x j t (offset i m) (stamp i+1)).2=(!c) := by
  obtain ⟨a,b,r⟩ := rank i m (2*(stamp i+1))
  rw [h.matching r _ (by omega)]
  exact Hold.even i a c l

theorem Ready.odd (h : Ready x j t (offset i m) c) (l : counter.tap i%2≠0) :
    trace x j t (offset i m) (stamp i+1)=(true,c) := by
  obtain ⟨a,b,r⟩ := rank i m (2*(stamp i+1))
  rw [h.matching r _ (by omega)]
  exact (Hold.odd i a c l).1

theorem Ready.read (h : Ready x j t k c) (m : Nat) :
    value x j t k c m=k%2^m := by
  let n := m+counter.tap m+2
  obtain ⟨a,b,r⟩ := lift k n
  let raw := fun i => Lane.sense (trace x j t k (i/2+1)) i
  have p : counter.decode (lens c 1) raw m=a%2^m := by
    apply counter.read (Lane.law port (First.pad.out c) 1)
    intro i hi
    have f := counter.increasing hi
    unfold raw
    rw [h.matching r _ (by unfold n;omega)]
    have q := congrFun (stage a c (n:=1) (by decide)) (counter.tap i)
    rw [bus,Lane.serial,Lane.pairs,
      show port-1+2*↑(1:Nat)=port+1 by omega] at q
    exact q
  change (135*counter.decode (lens c 1) raw m)%2^m=_
  rw [p,Nat.mul_mod_mod,r,show n=m+(counter.tap m+2) by unfold n;omega,
    Nat.pow_add,Nat.mul_assoc,Nat.add_mul_mod_self_left]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Dense
