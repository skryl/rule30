import Rule30.CompassGrowthCounterRaceMarchMachine

/-!
Finite control. A branch sees the reader-local raw bit for
its current PC, or coincidence with the mobile scout. The
western zero is the only occasion for a rest command.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March

structure Order where
  pc : Label
  cmd : Command
  act : Motion
  lag : Nat
  deriving DecidableEq, Repr

def raw (z : Row) (j : Int) : Label → Bool
  | .checkY => z (j+2)
  | .checkX => z (j+4)
  | .firstPut => z (j+2)
  | .collect | .put => z (j+23)
  | .east | .half => z (j+8)
  | _ => false

def route (bit here : Bool) : Label → Order
  | .checkY => if bit then ⟨.checkX,.none,.hold,27⟩ else ⟨.stop,.none,.hold,1⟩
  | .checkX => if bit then ⟨.checkY,.none,.hold,831⟩ else ⟨.firstPut,.start,.east,1⟩
  | .firstPut => if bit then ⟨.firstPut,.none,.hold,1⟩ else ⟨.collect,.none,.east,262⟩
  | .collect => if bit then ⟨.west true,.none,.east,23⟩ else ⟨.put,.none,.east,1⟩
  | .put => if bit then ⟨.collect,.none,.east,285⟩ else ⟨.put,.none,.hold,1⟩
  | .west f => if here then ⟨.east,.rest,.hold,13⟩ else ⟨.wy f,.none,.west,1⟩
  | .wy f => ⟨.wy2 f,.none,.west,1⟩
  | .wy2 f => ⟨.west f,.none,.west,cost f-2⟩
  | .east => if bit then ⟨.half,.none,.east,1⟩ else ⟨.west false,.none,.hold,9⟩
  | .half => if bit then ⟨.stop,.none,.hold,1⟩ else ⟨.ex,.none,.east,1⟩
  | .ex => ⟨.ex2,.none,.east,1⟩
  | .ex2 => ⟨.east,.none,.east,283⟩
  | .stop => ⟨.stop,.none,.hold,1⟩

def issue (pc : Label) (f : Place) (z : Row) := route (raw z f.reader pc) (caught f) pc

structure Watch where
  pc : Label
  act : Motion
  wait : Fin 831
  place : Place
  deriving DecidableEq, Repr

def pending (pc : Label) (a : Motion) (d : Nat) (f : Place) : Watch :=
  ⟨pc,if d=0 then .hold else a,⟨min d 830,by omega⟩,f⟩

def mark (pc : Label) (f : Place) := pending pc .hold 0 f

def tick (w : Watch) (z : Row) :=
  if w.wait.val=0 then
    let o := issue w.pc w.place z
    pending o.pc o.act (o.lag-1) (motion o.act (prepare w.place o.cmd))
  else pending w.pc w.act (w.wait.val-1) (motion w.act w.place)

def watch : Watch → Row → Nat → Watch
  | w, _, 0 => w
  | w, z, t+1 => watch (tick w z) (step z) t

theorem bounded (pc : Label) (f : Place) (z : Row) :
    0<(issue pc f z).lag ∧ (issue pc f z).lag≤831 := by
  cases pc <;> simp [issue,route,cost] <;> (repeat' split) <;> simp

theorem plus (w : Watch) (z : Row) (t u : Nat) :
    watch w z (t+u)=watch (watch w z t) (run z t) u := by
  induction t generalizing w z with
  | zero => rw [Nat.zero_add,watch,run]
  | succ t ih =>
    rw [Nat.succ_add,watch,watch,ih]
    rw [show run z (t+1)=run (step z) t by rw [Nat.add_comm,run_add];rfl]

variable {pc : Label} {a : Motion} {f : Place} {d k : Nat} {z : Row} {o : Order}

theorem pause (pc : Label) (a : Motion) (f : Place) (z : Row) (h : d≤830) (l : k≤d) :
    watch (pending pc a d f) z k=pending pc a (d-k) (steps a f k) := by
  induction k generalizing f d z with
  | zero => rfl
  | succ k ih =>
    have u : steps a f (k+1)=steps a (motion a f) k := by rw [Nat.add_comm,add];rfl
    rw [watch,tick,u,show d-(k+1)=d-1-k by omega]
    simp only [pending,Nat.min_eq_left h,if_neg (show d≠0 by omega)]
    exact ih (d:=d-1) (motion a f) (step z) (by omega) (by omega)

theorem depart (e : issue pc f z=o) (l : 0<k) (u : k≤o.lag) :
    watch (mark pc f) z k=pending o.pc o.act (o.lag-k) (steps o.act (prepare f o.cmd) k) := by
  have h : o.lag≤831 := by rw [←e];exact (bounded ..).2
  cases k with
  | zero => omega
  | succ k =>
    rw [watch,tick,show o.lag-(k+1)=o.lag-1-k by omega,
      show steps o.act (prepare f o.cmd) (k+1)=steps o.act (motion o.act (prepare f o.cmd)) k by rw [Nat.add_comm,add];rfl]
    change watch (pending _ _ _ _) _ _=_
    simp only [mark,pending,e]
    exact pause (d:=o.lag-1) (k:=k) _ _ _ _ (by omega) (by omega)

def Follows (pc : Label) (f : Place) (z : Row) (pc' : Label) (f' : Place) (k : Nat) :=
  ∃ (c : Command) (a : Motion),issue pc f z=⟨pc',c,a,k⟩ ∧ steps a (prepare f c) k=f'

variable {pc' : Label} {f' : Place}

theorem Follows.actual (h : Follows pc f z pc' f' k) :
    watch (mark pc f) z k=mark pc' f' := by
  obtain ⟨c,a,e,r⟩ := h
  have l := (bounded pc f z).1
  rw [e] at l
  rw [depart e l (Nat.le_refl _)]
  dsimp only
  rw [r,Nat.sub_self]
  rfl

theorem Follows.timing (h : Follows pc f z pc' f' k) :
    0<k ∧ k≤831 ∧ ∀u,0<u → u<k → (watch (mark pc f) z u).wait.val≠0 := by
  obtain ⟨c,a,e,_⟩ := h
  have l := bounded pc f z
  rw [e] at l
  refine ⟨l.1,l.2,?_⟩
  intro u lo hi
  rw [depart e lo (Nat.le_of_lt hi)]
  dsimp [pending]
  omega

def boot := pending .checkY .hold 25 dock

theorem start_time (z : Row) : watch boot z 25=mark .checkY dock := by
  rw [boot,pause _ _ _ _ (by decide) (by decide),parked]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
