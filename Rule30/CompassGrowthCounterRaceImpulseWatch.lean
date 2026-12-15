import Rule30.CompassGrowthCounterRaceImpulseRead

/-!
One additional control bit distinguishes the first sweep.
Before the first return, each trip to a debit lasts 286
ticks longer. The positions for each instruction remain
those of Grid, measured from a fixed input-dependent dock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (Order Pc)

structure Watch where
  first : Bool
  core : Grid.Watch
  deriving DecidableEq,Repr

def issue (f : Bool) (pc : Pc) (j : Int) (z : Row) : Order :=
  let u := Grid.issue pc j z
  match u.pc with
  | .debit _ => ⟨u.pc,u.lag+extra f,u.displacement⟩
  | _ => u

def keep (f : Bool) (pc : Pc) := if pc=.back then false else f
def mark (f : Bool) (pc : Pc) (j : Int) : Watch := ⟨f,Grid.mark pc j⟩

def tick (o : Int) (w : Watch) (z : Row) : Watch :=
  let v := w.core
  if v.wait.val=0 then
    let u := issue w.first v.pc v.j (panel o z)
    ⟨keep w.first u.pc,Grid.act v.j u⟩
  else ⟨w.first,Grid.act v.j ⟨v.pc,v.wait.val,v.rest.val⟩⟩

def watch (o : Int) : Watch → Row → Nat → Watch
  | w,_,0 => w
  | w,z,n+1 => watch o (tick o w z) (step z) n

def Follows (o : Int) (f : Bool) (pc : Pc) (j : Int) (z : Row)
    (g : Bool) (pc' : Pc) (j' : Int) (k : Nat) :=
  g=keep f pc' ∧ ∃d : Int,issue f pc j (panel o z)=⟨pc',k,d⟩ ∧ j+d=j'

theorem bounded (f : Bool) (pc : Pc) (j : Int) (z : Row) :
    Grid.Valid (issue f pc j z) := by
  have e : extra f≤286 := by unfold extra;split <;> decide
  cases pc <;> simp [issue,Grid.issue,Grid.Valid] <;> (repeat' split) <;> simp_all <;> omega

theorem speed (o : Int) (w : Watch) (z : Row) :
    w.core.j-1≤(tick o w z).core.j ∧ (tick o w z).core.j≤w.core.j+1 := by
  unfold tick
  dsimp only
  split <;> dsimp [Grid.act,Grid.pending,Grid.stride] <;> (repeat' split) <;> omega

theorem plus (o : Int) (w : Watch) (z : Row) (n k : Nat) :
    watch o w z (n+k)=watch o (watch o w z n) (run z n) k := by
  induction n generalizing w z with
  | zero => rw [Nat.zero_add,watch,run]
  | succ n ih =>
    rw [Nat.succ_add,watch,ih,watch]
    rw [show run z (n+1)=run (step z) n by rw [Nat.add_comm,run_add];rfl]

variable {pc pc' : Pc} {f g : Bool} {o j j' d : Int} {z : Row} {k : Nat}

theorem pause (o : Int) (f : Bool) (pc : Pc) (j : Int) (z : Row)
    (a : k≤857) (l : -↑k≤d) (r : d≤↑k) :
    watch o ⟨f,Grid.pending pc j k d⟩ z k=mark f pc (j+d) ∧
    ∀n<k,(watch o ⟨f,Grid.pending pc j k d⟩ z n).core.wait.val≠0 := by
  induction k generalizing d j z with
  | zero =>
    rw [show d=0 by omega,Int.add_zero]
    exact ⟨rfl,fun n h => by omega⟩
  | succ k ih =>
    have h : tick o ⟨f,Grid.pending pc j (k+1) d⟩ z=
        ⟨f,Grid.pending pc (j+Grid.stride d) k (d-Grid.stride d)⟩ := by
      simp [tick,Grid.pending,Grid.act,Nat.min_eq_right a,
        Int.min_eq_right (by omega : d≤857),Int.max_eq_right (by omega : -857≤d)]
    obtain ⟨u,v⟩ := Grid.residual l r
    obtain ⟨s,w⟩ := ih (j+Grid.stride d) (step z) (by omega) u v
    constructor
    · rw [watch,h,s,show j+Grid.stride d+(d-Grid.stride d)=j+d by omega]
    intro n q
    cases n with
    | zero => dsimp [watch,Grid.pending];omega
    | succ n => rw [watch,h];exact w _ (by omega)

theorem Follows.bounds (p : Follows o f pc j z g pc' j' k) : 0<k ∧ k≤857 := by
  obtain ⟨_,d,e,_⟩ := p
  have h := bounded f pc j (panel o z)
  rw [e] at h
  exact ⟨h.1,h.2.1⟩

theorem Follows.actual (p : Follows o f pc j z g pc' j' k) :
    watch o (mark f pc j) z k=mark g pc' j' ∧
    ∀n,0<n → n<k → (watch o (mark f pc j) z n).core.wait.val≠0 := by
  obtain ⟨rfl,d,e,rfl⟩ := p
  have h := bounded f pc j (panel o z)
  rw [e] at h
  dsimp [Grid.Valid] at h
  cases k with
  | zero => omega
  | succ k =>
    have u : tick o (mark f pc j) z=
        ⟨keep f pc',Grid.pending pc' (j+Grid.stride d) k (d-Grid.stride d)⟩ := by
      change (let r := issue f pc j (panel o z)
              Watch.mk (keep f r.pc) (Grid.act j r))=_
      rw [e];rfl
    obtain ⟨v,w⟩ := Grid.residual h.2.2.1 h.2.2.2
    obtain ⟨r,q⟩ := pause o (keep f pc') pc' (j+Grid.stride d) (step z) (by omega) v w
    constructor
    · rw [watch,u,r,show j+Grid.stride d+(d-Grid.stride d)=j+d by omega]
    intro n l a
    cases n with
    | zero => omega
    | succ n => rw [watch,u];exact q _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
