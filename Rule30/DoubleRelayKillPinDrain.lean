import Rule30.DoubleRelayKillPinShift

/-!
A concrete source lets pair 11 drain, and returns every other pair
unchanged. The same two stationary sites give a recurrent raw decision
on the 01 branch and an actual missing contact on the 11 branch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Serial (writeTime returnTime)
open PeriodTest.Pulse (complete)
set_option Elab.async false

def drain (z : Bits) : Option Bits := if z=both then none else some z
def pick (b : Bool) : Bits := (!b,true)
def finished (s : Supply) (k : Nat) := index s (k+1) 0
def final (s : Supply) (k : Nat) := marker s k 5
def seed (s : Supply) (b : Bool) := input s drain (pick b)
def answer (s : Supply) (b : Bool) := result s drain (pick b)
def alternate (s : Supply) (b : Bool) (k : Nat) := edited (seed s b) (finished s k)

variable (s : Supply) (b : Bool) (k : Nat)

theorem spin (b : Bool) (k : Nat) :
    Renew.spin drain (pick b) (k+1)=if b then some (pick true) else none := by
  induction k with
  | zero => cases b <;> rfl
  | succ k ih => rw [Renew.spin,ih];cases b <;> rfl

theorem spin_iff (b : Bool) (i : Nat) :
    Renew.spin drain (pick b) i=none ↔ b=false ∧ 0<i := by
  cases i with
  | zero => simp [Renew.spin]
  | succ j => rw [spin];cases b <;> simp

theorem together : final s k+1=finished s k := by
  unfold final finished marker index
  rw [Nat.mul_succ]
  unfold turns resume
  omega

theorem selected : answer s b (finished s k)=act b := by
  rw [answer,finished,atTime _ _ _ _ _ (positive _),spin,opened]
  cases b <;> rfl

theorem firstPin :
    let x := seed s b
    let u := time (finished s k)
    run x u (-300)=b ∧ run x u (-303)=b ∧ run x (u+2) (-301)=b := by
  have e : result s drain (pick b) (finished s k)=act b := selected s b k
  have a := measured s drain (pick b) (finished s k)
  rw [e] at a
  have v : decide (act b≠0)=b ∧ decide (act b=2)=b := by cases b <;> decide
  rw [v.1,v.2] at a
  exact ⟨a.1,(switch e).1,a.2⟩

theorem corrected :
    let x := alternate s b k
    let n := finished s k
    x (time n) (-303)=(!b) ∧ x (time n+2) (-301)=(!b) ∧
      Pent.read (x (returnTime n))=act (!b) := by
  have e : result s drain (pick b) (finished s k)=act b := selected s b k
  obtain ⟨l,t,g⟩ := switch e
  dsimp only [alternate,seed]
  refine ⟨?_,?_,?_⟩
  · rw [edited,if_neg (by omega),Nat.sub_self,run,toggle,Recurrent.toggle,if_pos rfl,l]
  · rw [edited,if_neg (by omega),Nat.add_sub_cancel_left]
    exact t
  rw [after _ _ _ (by unfold returnTime writeTime;omega),
    show returnTime (finished s k)-writeTime (finished s k)=5903 by
      unfold returnTime writeTime;omega]
  exact g.arrival.2.readout

theorem preserved (i : Nat) (j : Int) (l : j< -2) :
    let u := returnTime (finished s k+i)
    alternate s b k u j=run (seed s b) u j :=
  shared (s:=s) (f:=drain) (z:=pick b) (w:=pick (!b)) (selected s b k) (selected s (!b) k) i j l

theorem answer_zero (i : Nat) :
    answer s b i=0 ↔ b=false ∧ turns s.later≤i := by
  rw [answer,stopped,spin_iff]
  apply and_congr_right
  intro _
  constructor
  · intro l
    by_cases u : i<turns s.later
    · rw [Nat.div_eq_of_lt u] at l;omega
    omega
  exact fun l => Nat.div_pos l (positive _)

theorem report (t : Nat) :
    complete (Beat.trace (seed s b)) t ↔
      ∃ i,t=6566*i+6034 ∧ b=false ∧ turns s.later≤i := by
  rw [seed,(packets _ _ _).view.complete]
  change (∃ i,t=6566*i+6034 ∧ answer s b i=0) ↔ _
  simp only [answer_zero]

theorem changedReport (t : Nat) :
    complete (column (seed s b) (finished s k)) t ↔
      ∃ i,t=6566*i+6034 ∧ turns s.later≤i ∧ (if i<finished s k then b=false else b=true) := by
  have h := newPackets (s:=s) (f:=drain) (z:=pick b) (w:=pick (!b))
    (selected s b k) (selected s (!b) k)
  rw [seed,h.view.complete]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  change (if i<finished s k then answer s b i else answer s (!b) i)=0 ↔ _
  split <;> simp [answer_zero,and_comm]

theorem liveForever (t : Nat) : ¬complete (Beat.trace (seed s true)) t := by
  rw [report];simp

theorem restored (t : Nat) : ¬complete (column (seed s false) (finished s 0)) t := by
  rw [changedReport]
  rintro ⟨i,_,v,g⟩
  rw [show finished s 0=turns s.later by simp [finished,index],if_neg (by omega)] at g
  contradiction

theorem interrupted (t : Nat) :
    complete (column (seed s true) (finished s k)) t ↔
      ∃ i,finished s k≤i ∧ t=6566*i+6034 := by
  rw [changedReport]
  have a : turns s.later≤finished s k := by unfold finished index;rw [Nat.mul_succ];omega
  constructor
  · rintro ⟨i,v,_,g⟩
    exact ⟨i,by split at g <;> first | contradiction | omega,v⟩
  rintro ⟨i,l,v⟩
  exact ⟨i,v,by omega,by rw [if_neg (by omega)]⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
