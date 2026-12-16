import Rule30.CompassQueueFlareDriftScanWave

/-! A memoryless whole-queue readout uses a width calibration m and a single current row. The only timing input after the first contact is the level at site two. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

def regular (x : Row) (q : Nat) : Bool :=
  (x (7+286*↑q) == !x 0) && !(x (11+286*↑q))

def openTo (x : Row) : Nat → Bool
  | 0 => true
  | r+1 => openTo x r && regular x r

def found (x : Row) (q : Nat) := lit x q && openTo x q

def locate (x : Row) : Nat → Option Nat
  | 0 => if found x 0 then some 0 else none
  | r+1 => match locate x r with
    | some q => some q
    | none => if found x (r+1) then some (r+1) else none

def view (m : Nat) (x : Row) :=
  match locate x (last m) with
  | none => if x 0=even m then low (pairs (m+1)) else high (true::pairs m)
  | some q => state m q

def readAt (m : Nat) (x : Row) (j : Nat) := view m (run x (tickAt m j))
def wait (hi : Bool) : Nat := if hi then 571 else 573

variable {m i j q : Nat} {x : Row}

theorem clear (u : ∀r≤q,found x r=false) : locate x q=none := by
  induction q with
  | zero => simp [locate,u _ (Nat.le_refl _)]
  | succ q ih =>
    rw [locate,ih (fun r h => u r (by omega)),u _ (Nat.le_refl _)]
    rfl

theorem detects (w : found x q=true) (u : ∀r<q,found x r=false) (n : Nat) (l : q≤n) :
    locate x n=some q := by
  induction n with
  | zero => have : q=0 := by omega
            subst q;rw [locate,if_pos w]
  | succ n ih =>
    by_cases p : q=n+1
    · subst q
      rw [locate,clear (q:=n) (fun r h => u r (by omega)),w];rfl
    rw [locate,ih (by omega)]

theorem parity (h : j≤span m i) : even (m+j)=even (span m i-j) := by
  simp only [even,decide_eq_decide,span] at *
  omega

theorem access {x : Row} (q : Nat) :
    openTo x q=true ↔ ∀r<q,regular x r=true := by
  induction q with
  | zero => simp [openTo]
  | succ q ih =>
    rw [openTo,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,b⟩ r l
      by_cases e : r=q
      · exact e.symm ▸ b
      exact h _ (by omega)
    exact fun f => ⟨fun r l => f r (by omega),f _ (by omega)⟩

theorem space {q : Nat} {x : Row}
    (h : Band x (1+286*↑q) (phase (if even q then 17 else 16)) 5
      (flight (if even q then 17 else 16))) : openTo x q=true := by
  apply (access q).mpr
  intro r l
  rw [regular,(pins h).1,h.1 _ (by omega),h.1 _ (by omega)]
  cases e : even q
  · rw [if_neg (by decide),same (j:=phase 16+6) (by omega),
      same (i:=phase 16+(11+286*↑r-(1+286*↑q))) (j:=phase 16+10) (by omega)];decide
  rw [if_pos rfl,same (j:=phase 17+6) (by omega),
    same (i:=phase 17+(11+286*↑r-(1+286*↑q))) (j:=phase 17+10) (by omega)];decide

def BandAt (x : Row) (q : Nat) :=
  Band x (1+286*↑q) (phase (if even q then 17 else 16)) 5
      (flight (if even q then 17 else 16))

theorem correct (l : q≤last m) (h : BandAt x q) :
    x 0=even q ∧ locate x (last m)=some q := by
  obtain ⟨b,v,r⟩ := pins (q:=q) h
  refine ⟨b,detects ?_ ?_ _ l⟩
  · simp [found,lit,b,v,space (q:=q) h]
  intro k z
  rw [found,lit,b]
  by_cases g : even k=even q
  · simp [g,r k z g]
  simp [Ne.symm g]

theorem grid (l : i≤m) (h : j≤span m i) :
    let x := run (yes (span m i)) (tickAt m j)
    x 0=even (m+j) ∧ locate x (last m)=some (span m i-j) := by
  have v := correct (m:=m) (q:=span m i-j) (by unfold last span;omega) (portrait h)
  exact ⟨v.1.trans (parity h).symm,v.2⟩

theorem positive (l : i≤m) (h : j≤span m i) :
    readAt m (yes (span m i)) j=state m (span m i-j) := by
  rw [readAt,view,(grid l h).2]

theorem negative (m j : Nat) : readAt m bare j=steady m j := by
  have t := bland m j
  have f (q : Nat) : found (run bare (tickAt m j)) q=false := by
    rw [found,lit,t.1]
    by_cases g : even q=even (m+j)
    · simp [g,t.2 q g]
    simp [Ne.symm g]
  rw [readAt,view,clear (fun q _ => f q)]
  dsimp only
  rw [t.1,steady]
  have e : even (m+j)=even m ↔ j%2=0 := by
    simp only [even,decide_eq_decide]
    omega
  simp only [e]

theorem cadence (m j : Nat) :
    tickAt m (j+1)=tickAt m j+wait (even (m+j)) := by
  unfold tickAt wait even
  split <;> split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem clocked (m j : Nat) : clock (tickAt m j)=even (m+j) := by
  rw [clock,tickAt]
  cases e : even (m+j)
  · rw [if_neg (by decide),same (j:=40+39*49) (by omega)];decide
  rw [if_pos rfl,same (j:=40+39*50) (by omega)];decide

theorem synchronized (k : Nat) (h : j<k) :
    tickAt m (j+1)=tickAt m j+wait (run (yes k) (tickAt m j) 2) := by
  have b : tickAt m j<date k := by unfold tickAt date;split <;> omega
  have t := (signal k).1 _ b
  rw [trace,clocked] at t
  rw [t,cadence]

theorem beats (m j : Nat) :
    tickAt m (j+1)=tickAt m j+wait (run bare (tickAt m j) 2) := by
  have h := Mill.Socket.neutral (tickAt m j)
  rw [trace,clocked] at h
  rw [h,cadence]

theorem exhaust (m i : Nat) :
    tickAt m (span m i)=date (span m i) := by
  rw [tickAt,if_pos (by simp only [even,decide_eq_true_eq,span];omega),date]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan
