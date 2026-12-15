import Rule30.WatchHeadCanalChime

/-! Exhaust all sixteen assignments on four simultaneous real
data cells. In each of the fifteen nontrivial interventions a
finite trace ends in the closed prefix set. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime

def put (z k : Nat) (a : Bool) := if z.testBit k=a then z else z ^^^ 2^k
def changed (w : Input) :=
  put (put (put (put cap 200 w.1) 199 w.2.1) 197 w.2.2.1) 194 w.2.2.2
def assign (n : Nat) (w : Input) (x : Row) :=
  trial (trial (trial (trial x (site n+201) w.1)
    (site n+200) w.2.1) (site n+198) w.2.2.1) (site n+195) w.2.2.2
def trialRow (n : Nat) (w : Input) := assign n w (run (board n true) 170)

theorem set (b : Int) (t z k : Nat) (a : Bool) :
    trial (lay b t z) (b+1+↑k) a=lay b t (put z k a) := by
  rw [put];split
  · rename_i h
    rw [←h,←upper b t z k,identity]
  rename_i h
  rw [←complement,flip,upper,Bool.eq_not_of_ne h, Bool.not_not]

variable (n : Nat) (w : Input)

theorem literal : pins n (trialRow n w)=w := by
  simp only [pins,trialRow,assign,trial,if_pos rfl,if_neg (by omega : site n+201≠site n+195),
    if_neg (by omega : site n+201≠site n+198),if_neg (by omega : site n+201≠site n+200),
    if_neg (by omega : site n+200≠site n+195),if_neg (by omega : site n+200≠site n+198),
    if_neg (by omega : site n+198≠site n+195)]
  rfl

theorem untouched (i : Int) (a : i≠site n+201) (b : i≠site n+200)
    (c : i≠site n+198) (d : i≠site n+195) :
    trialRow n w i=run (board n true) 170 i := by
  simp [trialRow,assign,trial,a,b,c,d]

theorem physical : trialRow n w=lay (site n) 170 (changed w) := by
  rw [trialRow,assign,(field n).2,
    show site n+201=site n+1+↑(200:Nat) by omega,set,
    show site n+200=site n+1+↑(199:Nat) by omega,set,
    show site n+198=site n+1+↑(197:Nat) by omega,set,
    show site n+195=site n+1+↑(194:Nat) by omega,set]
  rfl

theorem natural : trialRow n key=run (board n true) 170 := by
  rw [physical,(field n).2,show changed key=cap by decide +kernel]

def lock : Input → Nat
  | (false,false,false,false) => 1079
  | (false,false,false,true) => 1183
  | (false,false,true,false) => 1079
  | (false,false,true,true) => 1092
  | (false,true,false,false) => 962
  | (true,false,false,false) => 1326
  | (true,false,false,true) | (true,true,true,false) => 1027
  | (true,true,true,true) => 988
  | _ => 806

set_option maxRecDepth 16000
set_option maxHeartbeats 25000000
set_option Elab.async false

theorem checked :
    w=key ∨ inspect sleeps (lock w-170) 170 (changed w)=true := by
  rcases w with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem veto (h : w≠key) : Off (trialRow n w) (site n) := by
  rw [physical]
  exact silent ((checked w).resolve_left h) _

theorem lateLeft :
    Off (flip (run (board n true) 182) (site n+212)) (site n) := by
  rw [(pairField n).2,show site n+212=site n+1+↑(211:Nat) by omega,complement]
  exact silent (k:=1027-182) (by decide +kernel) _

theorem lateRight :
    Off (flip (run (board n true) 182) (site n+210)) (site n) := by
  rw [(pairField n).2,show site n+210=site n+1+↑(209:Nat) by omega,complement]
  exact silent (k:=806-182) (by decide +kernel) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
