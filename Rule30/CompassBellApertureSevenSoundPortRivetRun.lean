import Rule30.CompassBellApertureSevenSoundPortRivetRead

/-! The same closed receiver handles any sequence of pairs.
Both orders of disagreement give the same date. In particular
consecutive 11 comparisons can recur arbitrarily often. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet

def Live (p : Feed) (j : Nat) := ∀i<j,(p i).1=(p i).2
def Fault (p : Feed) (j : Nat) := Live p j ∧ (p j).1≠(p j).2
def date (j : Nat) := 26*j+25
def stopped (x : Row) := ∃t, missing (run x t)=true

structure FirstLoss (x : Row) (t : Nat) : Prop where
  earlier : ∀u<t, Regular (run x u) u
  due : t%13=12
  on : gate (run x t)=true
  low : run x t 0=false
  hit : Sound.alarmBit.fires (run x t)

variable {p : Feed} {x : Row} {j t : Nat}

theorem FirstLoss.first (h : FirstLoss x t) :
    tick (run x t)=false ∧ missing (run x t)=true ∧
    ∀u<t, missing (run x u)=false ∧ ¬Sound.alarmBit.fires (run x u) := by
  simp only [tick,missing,h.on,h.low]
  exact ⟨rfl,rfl,fun u l=>⟨(h.earlier u l).intact,(h.earlier u l).2.2⟩⟩

theorem FirstLoss.unique {s : Nat} (h : FirstLoss x t) (g : FirstLoss x s) : t=s := by
  have a : ¬s<t := fun e=>(h.earlier _ e).2.2 g.hit
  have b : ¬t<s := fun e=>(g.earlier _ e).2.2 h.hit
  omega

theorem stageAt (h : Stage x p) (v : Live p j) :
    Stage (run x (26*j)) (rest p j) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,show rest p 0=p by funext i;simp [rest]]
    exact h
  | succ j ih =>
    have u : (rest p j 0).1=(rest p j 0).2 := v j (by omega)
    have d := forward (ih (fun i l=>v i (by omega))) u
    rw [show rest (rest p j) 1=rest p (j+1) by funext i;simp [rest,Nat.add_assoc]] at d
    rw [Nat.mul_succ,run_add]
    exact d

theorem reading (h : Stage x p) (v : Live p j) :
    Pins (run x (26*j+24)) (p j).1 (p j).2 ∧
      Verdict (run x (date j)) (p j).1 (p j).2 := by
  rw [date,run_add,run_add]
  exact probe (stageAt h v)

theorem during (h : Stage x p) (v : Live p j) (l : t<date j) : Regular (run x t) t := by
  let k := t/26
  let i := t%26
  have lt : i<26 := by unfold i;omega
  have e : t=26*k+i := by unfold k i;omega
  have u : k≤j := by unfold k date at *;omega
  have d := stageAt h (j:=k) (fun q a=>v q (by omega))
  have y : Regular (run (run x (26*k)) i) i := by
    by_cases m : k<j
    · exact matching d (v k m) lt
    exact silent d (by unfold date at *;omega)
  rw [←run_add,←e] at y
  rw [Regular,show t%13=i%13 by omega]
  exact y

theorem failed (h : Stage x p) (v : Fault p j) : FirstLoss x (date j) := by
  have u := (reading h v.1).2
  have e := u.bad v.2
  exact ⟨fun _ a=>during h v.1 a,by unfold date;omega,u.on,e.1,e.2.2.2⟩

theorem forever (h : Stage x p) (v : ∀j,(p j).1=(p j).2) (s : Nat) :
    Regular (run x s) s :=
  during (j:=s) h (fun i _=>v i) (by unfold date;omega)

theorem someFault (v : ∃i,(p i).1≠(p i).2) : ∃j,Fault p j := by
  obtain ⟨i,g⟩ := v
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : Live p i
    · exact ⟨i,a,g⟩
    unfold Live at a
    simp only [Classical.not_forall,not_imp] at a
    obtain ⟨j,l,b⟩ := a
    exact ih _ l b

theorem exact (h : Stage x p) :
    Sound.alarmBit.eventually x ↔ ∃i,(p i).1≠(p i).2 := by
  constructor
  · rintro ⟨t,u⟩
    apply Classical.byContradiction
    intro g
    simp only [not_exists,Classical.not_not] at g
    exact (forever h g t).2.2 u
  intro e
  obtain ⟨i,v⟩ := someFault e
  exact ⟨_,(failed h v).hit⟩

theorem clock (h : Stage x p) : stopped x ↔ Sound.alarmBit.eventually x := by
  rw [exact h]
  constructor
  · rintro ⟨t,u⟩
    apply Classical.byContradiction
    intro g
    simp only [not_exists,Classical.not_not] at g
    rw [(forever h g t).intact] at u
    contradiction
  intro e
  obtain ⟨i,v⟩ := someFault e
  exact ⟨_,(failed h v).first.2.1⟩

theorem timing (h : Stage x p) :
    FirstLoss x t ↔ ∃j,Fault p j ∧ t=date j := by
  constructor
  · intro g
    obtain ⟨j,v⟩ := someFault ((exact h).mp ⟨_,g.hit⟩)
    exact ⟨j,v,g.unique (failed h v)⟩
  rintro ⟨j,v,rfl⟩
  exact failed h v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
