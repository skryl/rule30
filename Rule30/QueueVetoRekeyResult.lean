import Rule30.QueueVetoRekeyUniversal

/-! Quantifiers over the prepared installations. The western
support and deadline are common across every source at a given
slot. One orbit serving all the slots remains open. -/
namespace Rule30.QueueVeto.Rekey
open Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
theorem reachesZero (p : CTS.Program) (q : Panel) (w : Word) (s k r : Nat)
    (clock : 2∣q.P) (m : Int) (e : ∀i>m,q.e.seed i=false) :
    ∃a,∀i : Int,a≤i → row p q w s k r i=false := by
  let z := offset p q w s k r
  have a : ∀i>m,lead q s i=false := (Rotor.Front.Pair.Compass.Pulse.dark e _).2
  refine ⟨max (m+1+z) (q.tap (rank k)+z),?_⟩
  intro i l
  obtain ⟨x,rfl⟩ : ∃x : Int,i=x+z := ⟨i-z,by omega⟩
  have h : q.tap (rank k)≤x := by omega
  have g := right p q w s k r clock x h 0
  simp only [Int.natCast_zero,Int.add_zero] at g
  exact g.trans (a x (by omega))

open Penta.Pulse (source input tick timing)
open Penta.Chorus (flag)
open Boot (seed)
open DoubleRelay.Bobbin.Universal (initial)

namespace Universal


variable (p : Two.CM.Table) (s : Two.CM.State) (j r : Nat)
local notation "K" => tick j
local notation "U" => prefixOf p s j
local notation "Z" => seed deck (prefixOf p s j)

theorem common (a : Two.CM.Table) (b : Two.CM.State) (u : Nat)
    (l : u<deadline j r) (i : Int) (z : i≤281) :
    run (panel p s j r) u i=run (panel a b j r) u i :=
  together source deck U Z K r clock _ _ u l i z

theorem west (j r : Nat) :
    ∃a b,0<b ∧ a+b≤2^(2*(deadline j r+1+1034844+2097152)) ∧
      ∀p s,HiddenTile.Birch.Exterior (panel p s j r) a b := by
  obtain ⟨a,b,h,l,f⟩ := shared source deck (tick j) r clock
  exact ⟨a,b,h,l,fun p s => f (prefixOf p s j) _⟩

theorem east :
    ∃a,∀i : Int,a≤i → panel p s j r i=false :=
  reachesZero source deck U Z K r clock 2 (HeadSplit.above 1 0)

theorem held (dense : Bool) (i : Nat) :
    TagRelay.Apex.Beacon.Long.test TagRelay.Apex.Beacon.Long.count dense
      (panel p s j r) (deadline j r+i+Chorus.lag) ↔
      flag p s j ∧ ∃k,i=2097152*k := by
  have g := recorded source deck U Z K r clock (Boot.known deck U) (active p s j) dense i
  rw [prefixHead] at g
  exact g

theorem silent (dense : Bool) (h : ¬Two.CM.Terminates p s) (t : Nat) :
    ¬Chorus.matchAt (panel p s j r) dense t := by
  intro a
  exact h ((Penta.Pulse.terminates p s).mp ⟨j,(detects p s j r dense).mp ⟨t,a⟩⟩)

variable (rounds : Nat → Nat)

theorem fixed (dense : Bool) :
    (∃j,Chorus.reports (panel p s j (rounds j)) dense) ↔ Two.CM.Terminates p s := by
  simp only [detects]
  exact Penta.Pulse.terminates p s

theorem permanent (dense : Bool) :
    (∃i,∀j,i≤j → Chorus.reports (panel p s j (rounds j)) dense) ↔ Two.CM.Terminates p s := by
  simp only [detects]
  exact Penta.Pulse.permanent p s

theorem cofinal (dense : Bool) (service : Nat → Prop)
    (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧ Chorus.reports (panel p s j (rounds j)) dense) ↔
      Two.CM.Terminates p s := by
  simp only [detects]
  exact Penta.Pulse.retry p s service available cut

end Universal

end Rule30.QueueVeto.Rekey
