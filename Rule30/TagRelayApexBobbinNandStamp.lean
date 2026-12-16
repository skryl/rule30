import Rule30.TagRelayApexBobbinNand
import Rule30.TagRelayApexStampRun

/-! A single simultaneous strip reports the first empty FIFO at its
actual return time. No startup ticks or input-dependent phases are
excluded from the test. -/
namespace Rule30.TagRelay.Apex.Bobbin.Nand
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (line)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (scan)
set_option maxHeartbeats 2500000

def detector := Stamp.marker (Stamp.aperture 8)

theorem size : detector.start= -6181 ∧ detector.pattern.length=6210 := by
  constructor
  · rfl
  unfold detector Stamp.marker
  rw [List.length_ofFn]
  rfl

theorem fits (n : Nat) : Beacon.Long.Fits 8 (program n) := by
  intro x y i g
  apply Beacon.Long.standard (L:=visit) (r:=reader) (n:=distance spins)
    (y:=step.west (carry spins y)) g <;> decide

theorem marked (n : Nat) : Stamp.Marked 8 (program n) := by
  intro x y g
  exact Stamp.marks (r:=reader) (n:=distance spins)
    (y:=step.west (carry spins y)) g (by decide)

variable {x : Row} {i : Nibble} {a b : Bool}

theorem recurring (h : Prepared x i) (t : Nat) :
    detector.fires (run x t) ↔ ∃n,t=visit*n ∧ position i n=5 := by
  rw [detector,Stamp.stream h fits marked]
  simp only [clock,position]

theorem timed (g : Dock x a b) (t : Nat) :
    detector.fires (run x t) ↔ ∃n,t=468+visit*n ∧ position (target a b) n=5 := by
  constructor
  · intro e
    have d : Beacon.Long.test 8 true (run x 468) (t+1641) := by
      have w := Stamp.dense (m:=8) e
      rw [show t+2109=468+(t+1641) by omega,Beacon.Long.shift] at w
      exact w
    obtain ⟨n,h,p⟩ := (Beacon.Long.stream (accepted g) fits true _).mp d
    rw [clock] at h
    exact ⟨n,by omega,p⟩
  rintro ⟨n,rfl,p⟩
  rw [run_add]
  exact (recurring (accepted g) _).mpr ⟨n,rfl,p⟩

theorem column (g : Dock x a b) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔
      ∃n,t=468+visit*n+2109 ∧ position (target a b) n=5 := by
  by_cases l : t<468
  · have z : Beacon.Blank (run x 468) := by
      have q := (Beacon.frame (accepted g) regular 0).blank
      rw [clock,Nat.mul_zero,run] at q
      exact q
    exact iff_of_false (fun h => Beacon.gap h l (by change 468≤t+3263;omega) (by
      intro j u v;rw [run_add];exact z j u v)) (by rintro ⟨m,e,_⟩;omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 468≤t by omega)
  rw [Beacon.shift,alarm (accepted g)]
  exact exists_congr fun _ => and_congr (by omega) Iff.rfl

def count (a b : Bool) := 1+2*a.toNat+b.toNat

theorem onset (a b : Bool) (n : Nat) :
    position (target a b) n=5 ↔ ¬(a=true ∧ b=true) ∧ count a b≤n := by
  cases a <;> cases b
  · have e := cutoff (4+n)
    rw [later,show position 3 4=target false false by rfl] at e
    simp [e,count];omega
  · have e := cutoff (3+n)
    rw [later,show position 3 3=target false true by rfl] at e
    simp [e,count];omega
  · have e := cutoff (2+n)
    rw [later,show position 3 2=target true false by rfl] at e
    simp [e,count];omega
  have d := (cycle _ (by decide : target true true∈live) n).2
  have no : position (target true true) n≠5 := by
    intro p;rw [p] at d;exact (by decide : (5 : Nibble)∉live) d
  simp [no]

theorem schedule (g : Dock x a b) (t : Nat) :
    detector.fires (run x t) ↔
      ¬(a=true ∧ b=true) ∧ ∃k,t=468+visit*(count a b+k) := by
  rw [timed g]
  simp only [onset]
  constructor
  · rintro ⟨n,rfl,d,h⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨d,k,rfl⟩
  rintro ⟨d,k,rfl⟩
  exact ⟨_,rfl,d,by omega⟩

theorem nand (g : Dock x a b) :
    detector.eventually x ↔ ¬(a=true ∧ b=true) := by
  constructor
  · rintro ⟨t,h⟩
    exact ((schedule g t).mp h).1
  intro h
  exact ⟨_,(schedule g _).mpr ⟨h,0,rfl⟩⟩

theorem commands (a b : Bool) (t : Nat) :
    line source (initial a b) t=[] ↔
      ¬(a=true ∧ b=true) ∧ 7+5*count a b≤t := by
  cases a <;> cases b
  · simpa [count] using ForwardLoom.Bobbin.Logic.first (initial false false)
      (n:=11) (by decide +kernel) rfl t
  · simpa [count] using ForwardLoom.Bobbin.Logic.first (initial false true)
      (n:=16) (by decide +kernel) rfl t
  · simpa [count] using ForwardLoom.Bobbin.Logic.first (initial true false)
      (n:=21) (by decide +kernel) rfl t
  have no : line source (initial true true) t≠[] := by
    intro h
    have e := (Source.halt (initial true true)).mp ⟨t,h⟩
    obtain ⟨n,d⟩ := e
    have y : scan 0 (initial true true)=state 0 := rfl
    rw [y,←(fifo (by decide : (0 : Nibble)∈labels) n).2] at d
    have u := (cycle _ (by decide : (0 : Nibble)∈live) n).2
    rw [((chart _ (fifo (by decide : (0 : Nibble)∈labels) n).1).2.2.2).mp d] at u
    exact (by decide : (5 : Nibble)∉live) u
  simp [no]

end Rule30.TagRelay.Apex.Bobbin.Nand
