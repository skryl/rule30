import Rule30.QueueVetoLastRead

/-! At macro launches there is a one-cell version. The first
of the two comparisons is automatic every fourth command.
There is still no fixed spatial address. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192
open Queue.Tower.Sentry.Canal (Lower wall wall_read)
open Ruler (frame)
open Copper.GuardFork (Socket)
open Queue.Binary (Loaded)

def short (p : Program) (w : Word) (j t s : Nat) :=
  sample p w (j+2) (epoch w+t) s=sample p w (j+2) (2^j) s

variable {p : Program} {w : Word} {k t : Nat}

theorem originalLive (g : Route p (clock p w) (4*k) t) : live p w k := by
  have h := ((route (loaded p w) (initialAge p w) _ _).mp g).1
  exact fun i l d => h (4*i+1) (by omega) ((stopped p w i).mpr d)

theorem periodicSample {i r j n : Nat} (l : i<r) (s : Nat) :
    sample p w i (2^j+2^r*n) s=sample p w i (2^j) s := by
  let c := origin p w
  have g : frame (c.row (2^j+2^r*n)) s (c.tap i)=frame (c.row (2^j)) s (c.tap i) := by
    apply Ruler.same (a:=c.tap i) _ _ _ (Int.le_refl _)
    exact fun _ v => c.periodic _ _ _ _ (Int.lt_of_lt_of_le (c.decreasing l) v)
  rw [Clock.row,Clock.row,←Ruler.add,←Ruler.add] at g
  exact g

theorem oneCell (g : Route p (clock p w) (4*k) t) (s : Nat) :
    short p w (4*k) t s ↔ seen p w (4*k) t s := by
  have h := launch g
  rw [path_lift p (originalLive g)] at h
  let u := code (state p w k).tape
  have a : epoch w+t=2^(4*k)+2^(4*k+2)*(2+body u) := by
    rw [h]
    change age (4*k) (true::u)=_
    rw [age,body,Bool.toNat_true,Nat.pow_add,Nat.mul_assoc]
    conv => rhs; lhs; rw [←Nat.mul_one (2^(4*k))]
    rw [←Nat.mul_add]
    congr 1;omega
  rw [short,seen,rawPair,rawPair,Prod.mk.injEq,a,periodicSample (i:=4*k+1) (by omega)]
  simp

theorem lowMark (g : Route p (clock p w) (4*k) t) (s : Nat) :
    short p w (4*k) t s ↔ halted (state p w k) := by
  rw [oneCell g,authentic g,←(shaped p w (4*k)).exact.2,
    path_lift p (originalLive g)]
  change true::code (state p w k).tape=[true] ↔ _
  simp [empty,halted]

theorem single (p : Program) (w : Word) (s : Nat) :
    Halts next halted (initial p w) ↔
      ∃k t, Route p (clock p w) (4*k) t ∧ short p w (4*k) t s := by
  constructor
  · rintro ⟨k,h⟩
    change halted (state p w k) at h
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases a : live p w k
      · have r := (route (loaded p w) (initialAge p w) (4*k) _).mpr
          ⟨fun i l => through k a i (by omega),rfl⟩
        exact ⟨_,_,r,(lowMark r s).mpr h⟩
      exact Classical.byContradiction fun z => a fun i l b => z (ih i l b)
  rintro ⟨j,t,h,g⟩
  exact ⟨j,(lowMark h s).mp g⟩

end Rule30.QueueVeto.Last
