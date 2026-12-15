import Rule30.CompassGrowthCounterRaceBridgeMotion

/-!
The observer reads three cells at offsets −4, −3 and 0.
The X probe tests whether the two western cells differ.
A blank pair on the next row forces their equality,
regardless of the eastern continuation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge

def probe (p : Int) (z : Row) := z (p-4) ^^ z (p-3)

theorem forced {p : Int} {z : Row} (a : step z (p-3)=false)
    (b : step z (p-2)=false) : probe p z=false := by
  rw [step,show p-3-1=p-4 by omega,show p-3+1=p-2 by omega] at a
  rw [step,show p-2-1=p-3 by omega,show p-2+1=p-1 by omega] at b
  exact (by decide : ∀u v w s : Bool,localRule u v w=false →
    localRule v w s=false → (u ^^ v)=false) _ _ _ _ a b

theorem gate {m x y i : Nat} (h : x≤y) (l : i≤x) :
    probe (port m) (run (physical m x y) (turn i))=decide (i≠x) := by
  by_cases e : i=x
  · subst i
    rw [decide_eq_false (by simp)]
    exact forced (blank h (by omega) (by omega)) (blank h (by omega) (by omega))
  rw [probe,debit h l,above (by unfold ray launch turn;omega),
    west h (by unfold turn;omega) (by omega),normal,
    Queue.Flare.same (j:=100) (by unfold turn;omega),decide_eq_true e]
  decide

structure Order where
  pc : Label
  act : Act
  lag : Nat
  deriving DecidableEq, Repr

def route (positive bit left right : Bool) : Label → Order
  | .start => if positive then ⟨.pair,.stay,1⟩ else ⟨.last,.stay,1⟩
  | .pair => if bit then ⟨.stop,.stay,1⟩ else ⟨.start,.stay,857⟩
  | .last => if bit then ⟨.stop,.stay,1⟩ else ⟨.pay,.carry true,1⟩
  | .collect => if bit then ⟨.back false,.stay,1⟩ else ⟨.pay,.carry true,1⟩
  | .pay => if bit then ⟨.collect,.carry true,285⟩ else ⟨.pay,.stay,1⟩
  | .back d => if (if d then right else left) then ⟨.more d,.stay,1⟩
      else ⟨.give d,.walk d,1⟩
  | .give d => ⟨.back d,.walk d,285⟩
  | .more d => ⟨.back (!d),.carry d,286⟩
  | .stop => ⟨.stop,.stay,1⟩

def issue (pc : Label) (f : Place) (z : Row) :=
  route (probe f.reader z) (z f.reader)
    (decide (f.reader=f.left)) (decide (f.reader=f.right)) pc

structure Watch where
  pc : Label
  act : Act
  wait : Fin 857
  place : Place
  deriving DecidableEq, Repr

def pending (pc : Label) (a : Act) (d : Nat) (f : Place) : Watch :=
  ⟨pc,if d=0 then .stay else a,⟨min d 856,by omega⟩,f⟩

def mark (pc : Label) (f : Place) := pending pc .stay 0 f

def tick (w : Watch) (z : Row) :=
  if w.wait.val=0 then
    let o := issue w.pc w.place z
    pending o.pc o.act (o.lag-1) (motion o.act w.place)
  else pending w.pc w.act (w.wait.val-1) (motion w.act w.place)

def watch : Watch → Row → Nat → Watch
  | w, _, 0 => w
  | w, z, t+1 => watch (tick w z) (step z) t

theorem bounded (pc : Label) (f : Place) (z : Row) :
    0<(issue pc f z).lag ∧ (issue pc f z).lag≤857 := by
  cases pc <;> simp [issue,route] <;> (repeat' split) <;> simp

theorem plus (w : Watch) (z : Row) (t u : Nat) :
    watch w z (t+u)=watch (watch w z t) (run z t) u := by
  induction t generalizing w z with
  | zero => rw [Nat.zero_add,watch,run]
  | succ t ih =>
    rw [Nat.succ_add,watch,watch,ih]
    rw [show run z (t+1)=run (step z) t by rw [Nat.add_comm,run_add];rfl]

variable {pc : Label} {a : Act} {f : Place} {d k : Nat} {z : Row} {o : Order}

theorem pause (pc : Label) (a : Act) (f : Place) (z : Row) (h : d≤856) (l : k≤d) :
    watch (pending pc a d f) z k=pending pc a (d-k) (steps a f k) := by
  induction k generalizing f d z with
  | zero => rfl
  | succ k ih =>
    have u : steps a f (k+1)=steps a (motion a f) k := by rw [Nat.add_comm,add];rfl
    rw [watch,tick,u,show d-(k+1)=d-1-k by omega]
    simp only [pending,Nat.min_eq_left h,if_neg (show d≠0 by omega)]
    exact ih (d:=d-1) (motion a f) (step z) (by omega) (by omega)

theorem depart (e : issue pc f z=o) (l : 0<k) (u : k≤o.lag) :
    watch (mark pc f) z k=pending o.pc o.act (o.lag-k) (steps o.act f k) := by
  have h : o.lag≤857 := by rw [←e];exact (bounded ..).2
  cases k with
  | zero => omega
  | succ k =>
    rw [watch,tick,show o.lag-(k+1)=o.lag-1-k by omega,
      show steps o.act f (k+1)=steps o.act (motion o.act f) k by rw [Nat.add_comm,add];rfl]
    change watch (pending _ _ _ _) _ _=_
    simp only [mark,pending,e]
    exact pause (d:=o.lag-1) (k:=k) _ _ _ _ (by omega) (by omega)

def Follows (pc : Label) (f : Place) (z : Row) (pc' : Label) (f' : Place) (k : Nat) :=
  ∃ a : Act,issue pc f z=⟨pc',a,k⟩ ∧ steps a f k=f'

variable {pc' : Label} {f' : Place}

theorem Follows.actual (h : Follows pc f z pc' f' k) :
    watch (mark pc f) z k=mark pc' f' := by
  obtain ⟨a,e,r⟩ := h
  have l := (bounded pc f z).1
  rw [e] at l
  rw [depart e l (Nat.le_refl _)]
  dsimp only
  rw [r,Nat.sub_self]
  rfl

theorem Follows.timing (h : Follows pc f z pc' f' k) :
    0<k ∧ k≤857 ∧ ∀u,0<u → u<k → (watch (mark pc f) z u).wait.val≠0 := by
  obtain ⟨a,e,_⟩ := h
  have l := bounded pc f z
  rw [e] at l
  refine ⟨l.1,l.2,?_⟩
  intro u lo hi
  rw [depart e lo (Nat.le_of_lt hi)]
  dsimp [pending]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
