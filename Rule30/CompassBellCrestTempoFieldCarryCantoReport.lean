import Rule30.CompassBellCrestTempoFieldCarryCantoRead

/-! One temporal detector recognizes every real mark. A single edit after a high-high reading keeps that report and suppresses all later reports. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


def entered (r : Nat → Row) (t : Nat) := ∃p,sync r t p
def qualify (r : Nat → Row) (t : Nat) := sync r t 4 ∧ Ping.atSite r (t-1)=true
def report (r : Nat → Row) (t : Nat) :=
  (¬entered r t ∧ 91≤t ∧ Alto.hit r (t-91)) ∨ qualify r t

variable {r : Nat → Row} {n t u k i : Nat} {s : Bool}

theorem Timed.arrival (h : Timed r n) (t : Nat) : entered r t ↔ origin n≤t := by
  simp [entered,h t]

theorem Timed.asks (h : Timed r n) (t : Nat) :
    qualify r t ↔ ∃k,t=day n k+1 ∧ Ping.atSite r (day n k)=true := by
  rw [qualify,h]
  constructor
  · rintro ⟨⟨g,p⟩,b⟩
    let j := (t-origin n)/14
    have v : t=day n j+1 := by
      rw [date];unfold j clock Alto.phase origin Alto.window period at *;omega
    exact ⟨j,v,by rwa [v,Nat.add_sub_cancel] at b⟩
  rintro ⟨k,rfl,b⟩
  rw [Nat.add_sub_cancel]
  exact ⟨⟨Nat.le_trans (rises n k) (by omega),by
    rw [date];unfold clock Alto.phase origin Alto.window period;omega⟩,b⟩

theorem middle (h : Alto.Covered r n s) (k : Nat) : Ping.atSite r (day n k)=s := by
  rw [stable h (by have a := rises n k;unfold origin at a;omega),startPhase]
  cases s <;> decide

theorem matched (h : Alto.Covered r n s) (t : Nat) : qualify r t ↔ Alto.high r t := by
  rw [(normal h).asks,h.high]
  simp only [middle h]
  exact ⟨fun ⟨k,a,b⟩ => ⟨b,k,a⟩,fun ⟨b,k,a⟩ => ⟨k,a,b⟩⟩

theorem normalReport (h : Alto.Covered r n s) (t : Nat) : report r t ↔ Alto.report r t := by
  rw [report,Alto.report,matched h,(normal h).arrival]
  apply or_congr_left
  constructor
  · exact fun g => g.2
  intro v
  have e := h.2.only v.2.2
  exact ⟨by unfold origin Alto.window;omega,v⟩

theorem suppressed (h : Alto.Covered r n true) (k : Nat) (e : Bool) (t : Nat) :
    qualify (cut r (day n k) e) t ↔ t≤day n k+1 ∧ qualify r t := by
  rw [(recover h k e).asks,(normal h).asks]
  constructor
  · rintro ⟨j,rfl,b⟩
    by_cases g : j≤k
    · exact ⟨by rw [date,date];omega,_,rfl,middle h j⟩
    rw [cold h k e (by rw [date,date];omega),startPhase] at b
    contradiction
  rintro ⟨p,j,g,_⟩
  have l : day n j≤day n k := by omega
  refine ⟨_,g,?_⟩
  rw [same h k e (by have a : 1≤lag e := by cases e <;> decide
                     omega),middle h]

theorem priorHit (k : Nat) (e : Bool) (l : 91≤t) (b : t<origin n) :
    Alto.hit (cut r (day n k) e) (t-91) ↔ Alto.hit r (t-91) := by
  have g (i : Nat) (a : i≤t) :
      Ping.atSite (cut r (day n k) e) i=Ping.atSite r i := by
    rw [Ping.atSite,cut,earlier _ _ _ (Nat.le_trans a (Nat.le_trans (Nat.le_of_lt b) (rises _ _)))]
    rfl
  unfold Alto.hit Alto.pulseAt Alto.liveAt
  rw [g _ (by omega),g _ (by omega)]
  apply and_congr_left'
  apply exists_congr
  intro d
  rw [Ping.test,Ping.test,g _ (by omega),g _ (by omega),g _ (by omega),g _ (by omega)]

theorem reports (h : Alto.Covered r n true) (k : Nat) (e : Bool) (t : Nat) :
    report (cut r (day n k) e) t ↔ t≤day n k+1 ∧ report r t := by
  rw [report,report,(recover h k e).arrival,(normal h).arrival,suppressed h]
  by_cases b : t<origin n
  · have d := rises n k
    have p : t≤day n k+1 := by omega
    rw [and_iff_right p,and_iff_right p]
    by_cases l : 91≤t
    · rw [priorHit k e l b]
    simp [l]
  simp [Nat.le_of_not_lt b]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
