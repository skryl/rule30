import Rule30.WatchHeadCanalLandingCheck

/-! Route a chosen sparse contact to the fixed detector.
All earlier contacts survive the same installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
namespace Pattern
open Fast (Clock)
open Compass.Pulse (Word)
variable (p : CTS.Program) (w v : Word) (a n j d z : Nat)

def delay := offset (base p) v a (size a n)
def device := machine p w (delay p v a n) j d z

theorem source {l : Nat} (h : l≤j) (i : Nat) :
    let c := device p w v a n j d z
    let r := panel (base p) v a n
    c.row (Unison.elapsed p w i) (c.tap l)=r.row (Unison.date p w i) (r.tap l) := by
  dsimp only
  rw [device,atRank _ _ _ _ _ _ h,Unison.absolute]
  rfl

def test (c : Clock) (d j : Nat) :=
  ∀r<16,c.row d (c.tap (j+3*r+1))=true ∧ c.row d (c.tap (j+3*r+2))=true

theorem compare {i : Nat} (l : i≤n) (b : v.length<16) (e : rank a i+47≤j) :
    let k := a+16*i
    test (device p w v a n j d z) (Unison.elapsed p w k) (rank a i) ↔
      Unison.tapeAt p w k=v := by
  dsimp only
  rw [←exact (base p) v a n l b]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  simp only [source p w v a n j d z (l:=rank a i+3*r+1) (by omega),
    source p w v a n j d z (l:=rank a i+3*r+2) (by omega)]
  <;> rfl

def sample (r : Nat) (second : Bool) := rank a n+3*r+1+second.toNat
def port (r : Nat) (second : Bool) :=
  device p w (zeros 16) a n (sample a n r second) (Unison.elapsed p w (a+16*n)) z

theorem pulse (r : Nat) (second : Bool) :
    let q := panel (base p) (zeros 16) a n
    let u := Unison.tapeAt p w (a+16*n)
    Solo.Gate.heard (port p w a n z r second).x ↔
      (if second then guard q (rank a n) r u else head q (rank a n) r u)=false := by
  dsimp only
  have e := source p w (zeros 16) a n (sample a n r second)
    (Unison.elapsed p w (a+16*n)) z (Nat.le_refl _) (a+16*n)
  unfold port device at *
  rw [relay,e]
  cases second <;> rfl

theorem scan {r : Nat} (b : r<16) {u : Word}
    (e : Unison.tapeAt p w (a+16*n)=zeros r++u) :
    let h := Solo.Gate.heard (port p w a n z r false).x
    let g := Solo.Gate.heard (port p w a n z r true).x
    (h ↔ u.head?=some true) ∧ (¬h ∧ ¬g ↔ u.head?=some false) ∧ (¬h ∧ g ↔ u=[]) := by
  have l := calibrated (base p) (zeros 16) a n (Nat.le_refl _) r b
  have y : zeros 16=zeros r++false::zeros (15-r) := by
    unfold zeros
    rw [←List.replicate_succ,List.replicate_append_replicate,show r+(15-r+1)=16 by omega]
  let q := panel (base p) (zeros 16) a n
  have m : lights q (rank a n) r (zeros r++false::zeros (15-r)) := by
    rw [←y]
    exact l
  have f := alphabet q a n m u
  dsimp only
  simp only [pulse,e]
  simpa only [q,lights,Bool.false_eq_true,↓reduceIte,Bool.not_eq_false] using f

end Pattern
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
