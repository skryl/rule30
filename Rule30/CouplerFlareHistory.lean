import Rule30.CouplerFlareScan

/-! Include initialization and the ticks across the edit boundary.
Each incorrect word changes the first report. Every variant still
reports eventually. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

open Resend (arrival)

def branch (n : Nat) (f : Fault) (t : Nat) : Row :=
  if t<170 then run (board n true) t else run (trial n f) (t-170)

def doubles (y : Nat → Row) (t : Nat) := y t 2=false ∧ y (t+1) 2=false
def detectsFirst (y : Nat → Row) (t : Nat) := doubles y t ∧ ∀j<t,¬doubles y j

variable (n : Nat) (f : Fault)

theorem ordinary (t : Nat) : branch n 0 t=run (board n true) t := by
  rw [branch,natural]
  split
  · rfl
  rw [←run_add,Nat.add_sub_of_le (by omega)]

theorem early (t : Nat) (l : t≤176) (i : Int) (h : i≤site n+10) :
    branch n f t i=run (board n true) t i := by
  rw [branch]
  split
  · rfl
  rw [stable _ _ _ _ (by omega),Nat.add_sub_of_le (by omega)]

theorem suffix (t : Nat) (l : 176≤t) : branch n f t=run (restart n f) (t-176) := by
  rw [branch,if_neg (by omega),restart,←run_add,show 6+(t-176)=t-170 by omega]

theorem port (t : Nat) (l : t≤date f) :
    (arrival (branch n f t) (site n) ↔ t=20 ∨ t=date f) ∧
    (Port.pulse (branch n f t) (site n) ↔ t=date f) := by
  by_cases z : t<176
  · have p := contacts n t (by omega)
    have s := early n f t (by omega)
    simp only [arrival,Port.pulse,Port.raw,Port.phase] at p ⊢
    rw [s _ (by omega),s _ (by omega),s _ (by omega),s _ (by omega)]
    have g : 176<date f := by unfold date;omega
    rw [p.1,p.2]
    omega
  rw [suffix n f t (by omega)]
  unfold date at l ⊢
  have p := after n f (t-176) (by omega)
  rw [p.1,p.2]
  omega

theorem detector :
    detectsFirst (branch n f) (date f+29+26*n) := by
  have u : Column.initialPair (restart n f) (11*slot f+9+29+26*n) := by
    rw [Column.time (back n f),
      show 11*slot f+9+29+26*n+2=11*slot f+9+31+26*n by omega]
    exact found n f
  have transfer (t : Nat) (l : 176≤t) :
      doubles (branch n f) t ↔ Column.pair (restart n f) (t-176) := by
    rw [doubles,suffix n f t l,suffix n f (t+1) (by omega),Column.pair,
      show t+1-176=t-176+1 by omega]
  constructor
  · rw [transfer _ (by unfold date;omega),
      show date f+29+26*n-176=11*slot f+9+29+26*n by unfold date;omega]
    exact u.1
  intro j h v
  by_cases g : 176≤j
  · exact u.2 _ (by unfold date at h;omega) ((transfer j g).mp v)
  rw [doubles,early n f _ (by omega) _ (by unfold site;omega),
    early n f _ (by omega) _ (by unfold site;omega)] at v
  exact Column.quiet (ready n true) (fun i hi => (spatial n).2 i (by omega)) v

theorem timing :
    detectsFirst (branch n f) (1259+26*n) ↔ f=0 := by
  constructor
  · intro h
    have u := detector n f
    have b := Nat.le_of_not_gt (fun v => h.2 _ v u.1)
    have c := Nat.le_of_not_gt (fun v => u.2 _ v h.1)
    exact (exclusive f).mp (by omega)
  rintro rfl
  exact detector n 0

theorem veto :
    ¬arrival (branch n 1 1230) (site n) ∧
    arrival (branch n 1 1571) (site n) ∧
    detectsFirst (branch n 1) (1600+26*n) :=
  ⟨fun h => absurd ((port n 1 1230 (by decide)).1.mp h) (by decide),
    (port n 1 1571 (by decide)).1.mpr (.inr rfl),detector n 1⟩

end Rule30.Coupler.FlareMark
