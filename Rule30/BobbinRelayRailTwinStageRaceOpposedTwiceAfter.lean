import Rule30.BobbinRelayRailTwinStageRaceOpposedTwiceEnable

/-!
The late pair can be changed independently of the early enable.
When enabled, the outgoing marker is then 265 or I+265. The first
33 complete outgoing periods precede the late gate's effect.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def choose (i : Nat) (b c : Bool) := if b then (if c then 0 else i)+265 else 0
def tick (r : Nat) := 182+15*r
def site (r : Nat) : Int := -85+15*↑r
def view (x : Tape) (n : Nat) (b c : Bool) (r : Nat) :=
  if tick r<557 then steps (enabled x n b) (tick r-2) (far n+267)
  else steps (edited x n b c) (tick r-557) (far n+267)

variable {x y : Tape} {n i j k r : Nat} {a b c : Bool}

theorem setLate (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) (c : Bool) :
    Edge (edited x n true c) n i a ∧
    drop (edited x n true c) n=Keep.port c tail := by
  rw [edited,restore hn p h d]
  have e : ∀t<n,steps x 2 t=pair (steps x 2) n c t := by
    intro t ht
    rw [pair,replace,if_neg (by omega),replace,if_neg (by omega)]
  have v := Opposed.transport hn e h
  refine ⟨⟨v.ahead,v.marker⟩,?_⟩
  funext t
  cases t with
  | zero =>
    rw [drop,Nat.add_zero,pair,replace,if_neg (by omega),replace,if_pos rfl]
    cases c <;> rfl
  | succ t =>
    cases t with
    | zero =>
      rw [drop,pair,replace,if_pos rfl]
      cases c <;> rfl
    | succ t =>
      rw [drop,pair,replace,if_neg (by omega),replace,if_neg (by omega)]
      exact (congrFun (Keep.select h d) (t+2)).trans (Keep.common _ _ _ _ (by omega))

theorem extend (hn : 2≤n)
    (h : Primed x n pulse (15*i) (Turn.lead false)) (d : drop x n=Drain.base) (r : Nat) :
    Primed x (n+268*r) pulse (15*(i+12*r)) (Turn.lead false) ∧
    drop x (n+268*r)=Drain.base := by
  induction r with
  | zero => exact ⟨h,d⟩
  | succ r ih =>
    obtain ⟨u,e⟩ := ih
    obtain ⟨w,s⟩ := Stage.unpack (e.trans Drain.copies)
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact ⟨Drain.throughFront (by omega) u w,s⟩

theorem late (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) (c : Bool) :
    Ahead (steps (edited x n true c) 120) (far n+267+1) ((if c then 0 else i)+232) := by
  obtain ⟨u,w⟩ := setLate hn p h d c
  obtain ⟨v,s⟩ := Edge.late hn p u w
  obtain ⟨t,e⟩ := Stage.unpack s
  have a := advance (by omega) v t
  exact AndWave.exactFront (extend (by omega) a e 16).1

theorem cone (e : ∀s,n+2≤s → x s=y s) (l : n+2+2*k≤r) :
    steps x k r=steps y k r := by
  induction k generalizing r with
  | zero => exact e _ (by omega)
  | succ k ih =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤r)
    rw [Nat.add_comm 2 q,steps,steps,push,push,ih (by omega),ih (by omega),ih (by omega)]

theorem before (x : Tape) (n : Nat) (b c : Bool) (r : Nat) (l : r<33) :
    view x n b c r=steps (enabled x n b) (180+15*r) (far n+267) := by
  rw [view]
  split
  · rw [show tick r-2=180+15*r by unfold tick;omega]
  rw [show 180+15*r=555+(tick r-557) by unfold tick at *;omega,steps_add]
  apply cone (n:=n) _ (by unfold tick far;omega)
  intro s hs
  rw [edited,pair,replace,if_neg (by omega),replace,if_neg (by omega)]

theorem causal (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) (b c : Bool) (l : r≤choose i b c) :
    view x n b c r=(r != choose i b c) := by
  by_cases t : r<33
  · have e := AndWave.exactFront (active hn p h d b).1
    have m : r≤(if b then amount i j else 0) := by
      cases b <;> simp [choose,amount] at * <;> omega
    have z := forward_sample (r:=r) (n:=far n+267) e m
    rw [run_eq,←steps_add] at z
    rw [before _ _ _ _ _ t,z]
    cases b
    · rfl
    rw [bne_iff_ne.mpr (show r≠(if true then amount i j else 0) by simp [amount];omega),
      bne_iff_ne.mpr (show r≠choose i true c by unfold choose;simp;omega)]
  have on : b=true := by cases b <;> simp [choose] at * <;> omega
  subst b
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show 33≤r by omega)
  have e := late hn p h d c
  have z := forward_sample (r:=q) e (by simp [choose] at l;omega)
  rw [run_eq,←steps_add] at z
  rw [view,if_neg (by unfold tick;omega),
    show tick (33+q)-557=120+15*q by unfold tick;omega,z]
  rw [choose,if_pos rfl,show (if c then 0 else i)+265=33+((if c then 0 else i)+232) by omega]
  simp [bne]
  apply Bool.eq_iff_iff.mpr
  simp

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
