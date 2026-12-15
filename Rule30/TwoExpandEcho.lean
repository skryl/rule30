import Rule30.TwoExpandSimulation

/-!
A geometric specification for the three gains. Emit at site zero
at absolute time 4n. Fly right at speed one to the line t=5x,
then return at speed 1/3, 1 or 3/5 according to a finite controller.
These are target paths, not an assumption about Rule 30 transport.
-/
namespace Rule30.Two.Expand
variable {Q : Type} {p : Q → Instr Q} {c : Config Q} {d : Detector}
namespace Echo

inductive Speed where
  | slow
  | fast
  | middle
  deriving DecidableEq, Repr

def speed (op : Order Q) (t : Nat) : Speed :=
  match op with
  | .even _ _ => if (t%24)/4%2=0 then .fast else .slow
  | .triple _ _ => if (t%24)/4%3=0 then .middle else .slow
  | _ => .slow

def next (op : Order Q) (q : Q) (t : Nat) : Q :=
  match op with
  | .double u => u
  | .even u v => if (t%24)/4%2=0 then u else v
  | .triple u v => if (t%24)/4%3=0 then u else v
  | .halt => q

def distance : Speed → Nat → Nat
  | .slow,t => t/3
  | .fast,t => t
  | .middle,t => 3*t/5

def span : Speed → Nat → Nat
  | .slow,n => 3*n
  | .fast,n => n
  | .middle,n => (5*n+2)/3

def back (v : Speed) (n : Nat) := 5*n+span v n

def site (v : Speed) (n t : Nat) :=
  if t≤5*n then t-4*n else n-distance v (t-5*n)

theorem phase (op : Order Q) (q : Q) (t : Nat) :
    speed op (t+24)=speed op t ∧ next op q (t+24)=next op q t := by
  cases op <;> simp [speed,next]

theorem run {a : Q → Order Q} {s : State Q} (h : ¬done a s) :
    next (a s.1) s.1 (4*s.2)=(tick a s).1 ∧
    back (speed (a s.1) (4*s.2)) s.2=4*(tick a s).2 := by
  have x : (4*s.2%24)/4%2=s.2%2 := by omega
  have y : (4*s.2%24)/4%3=s.2%3 := by omega
  cases e : a s.1 <;> simp [done,e,tick,Order.apply,back,speed,next,x,y] at * <;>
    (try split) <;> simp_all [span] <;> omega

theorem turn (v : Speed) (n t : Nat) (l : 4*n≤t) (u : t≤5*n) :
    site v n t=t-4*n ∧ (t=5*site v n t ↔ t=5*n) := by
  rw [site,if_pos u];omega

theorem at_turn (v : Speed) (n : Nat) : site v n (5*n)=n := by
  rw [site,if_pos (Nat.le_refl _)];omega

theorem adjacent (v : Speed) (n t : Nat) :
    site v n (t+1)≤site v n t+1 ∧ site v n t≤site v n (t+1)+1 := by
  cases v <;> simp only [site,distance] <;> split <;> split <;> omega

theorem departed (v : Speed) (n t : Nat) (l : 5*n<t) :
    5*site v n t<t := by
  rw [site,if_neg (by omega)]
  omega

theorem alone (v : Speed) (n t : Nat) (l : 4*n<t) :
    site v n t=0 ↔ back v n≤t := by
  cases v <;> simp only [site,distance,back,span] <;> split <;> omega

theorem return_time {a : Q → Order Q} {s : State Q} (h : ¬done a s)
    (t : Nat) (l : 4*s.2<t) :
    site (speed (a s.1) (4*s.2)) s.2 t=0 ↔ 4*(tick a s).2≤t := by
  rw [alone _ _ _ l,(run h).2]

end Echo
end Rule30.Two.Expand
