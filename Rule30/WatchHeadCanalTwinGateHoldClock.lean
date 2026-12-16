import Rule30.WatchHeadCanalTwinGateHold

/-! Measurements precede any assignment at that tick.
The periodic schedule is independent of the sender and arrival date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
set_option Elab.async false

abbrev Schedule := Nat → Bool

def apply (f : Schedule) (t : Nat) (x : Row) :=
  if f (t/13) then
    if t%13=0 then veto x else if t%13=6 then shield x else x
  else x

def path (x : Row) (f : Schedule) : Nat → Row
  | 0 => x
  | t+1 => Rule30.step (apply f t (path x f t))

def Idle (x : Row) (t : Nat) :=
  (t%13=0 → x 6=false) ∧ (t%13=6 → x 10=false ∧ x 11=false)

def active (x : Row) (f : Schedule) (k : Nat) := path x f (13*k)

variable {x : Row} {f : Schedule} {t k : Nat}

theorem Idle.same (h : Idle x t) (f : Schedule) : apply f t x=x := by
  rw [apply];split
  · split
    · rename_i d;funext j;rw [veto];split
      · subst j;exact (h.1 d).symm
      rfl
    split
    · rename_i d;funext j;rw [shield];split
      · rename_i g;rcases g with rfl|rfl
        · exact (h.2 d).1.symm
        exact (h.2 d).2.symm
      rfl
    rfl
  rfl

theorem unchanged (f : Schedule) (h : ∀i<t,Idle (run x i) i) : path x f t=run x t := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [path,ih (fun k l => h k (by omega)),(h i (by omega)).same];rfl

theorem resumed (h : ∀j≥k,f j=false) (x : Row) (t : Nat) :
    path x f (13*k+t)=run (active x f k) t := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,path,apply,h _ (by omega),if_neg (by decide),ih];rfl

theorem entered (h : f k=true) (x : Row) (a : 0<t) (b : t≤6) :
    path x f (13*k+t)=run (veto (active x f k)) t := by
  induction t with
  | zero => omega
  | succ i ih =>
    rw [←Nat.add_assoc,path,apply,show (13*k+i)/13=k by omega,h,if_pos rfl]
    by_cases l : i=0
    · subst i;rw [if_pos (by omega)];rfl
    rw [if_neg (by omega),if_neg (by omega),ih (by omega) (by omega)];rfl

theorem reset (h : f k=true) (x : Row) (a : 0<t) (b : t≤7) :
    path x f (13*k+6+t)=run (shield (midway (active x f k))) t := by
  induction t with
  | zero => omega
  | succ i ih =>
    rw [←Nat.add_assoc,path,apply,show (13*k+6+i)/13=k by omega,h,if_pos rfl,
      if_neg (by omega)]
    by_cases l : i=0
    · subst i;rw [if_pos (by omega),Nat.add_zero,entered h x (by decide) (by decide)];rfl
    rw [if_neg (by omega),ih (by omega) (by omega)];rfl

theorem next (h : f k=true) (x : Row) : active x f (k+1)=again (active x f k) := by
  unfold active
  rw [show 13*(k+1)=13*k+6+7 by omega,reset h x (by decide) (by decide)];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
