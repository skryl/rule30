import Rule30.LampStopQuintRailPort

/-!
An ordinary Rule 30 installation for a counter subprogram. A live
Quint bit controls its initial marker. The physical zero test returns
to Quint in a fixed duration, leaving the prescribed continuation
intact. A change to the intermediate marker can also be propagated.
-/
namespace Rule30.LampStop.Quint.RailPort
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage
open Shadow.Control
open Grid.Revisit.ClockRail.Machine
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Program := List Restart.Op

def atWest (x : Row) (j : Int) : Tape := fun i => x (j-↑i)
def west (j : Int) (y : Row) := atWest y (j-14)
def reflect (j : Int) (s : Tape) : Row := fun i => s (j-14-i).toNat

def ticks (v : Program) := 17+Restart.age v
def width (v : Program) := 38+Restart.span v
def target (j : Int) (v : Program) := j+↑(ticks v)-↑(width v)
def result (v : Program) (b : Bool) := (Restart.finish v (0,b)).1==0
def Valid (v : Program) (b : Bool) := Restart.Valid v (0,b)
def pending (v : Program) (s : Tape) := Restart.load v (drive s)
def stock (j : Int) (v : Program) (y : Row) :=
  reflect j (send (pending v (west (target j v) y)))
def board (j : Int) (v : Program) (b : Bool) (y : Row) := face j (branch b) (stock j v y)

variable {x y : Row} {v : Program} {j : Int} {b : Bool}

private theorem view (x : Row) (j : Int) (t i : Nat) (l : 2*t≤i) :
    steps (atWest x j) t i=Rule30.run x t (j+↑t-↑i) := by
  induction t generalizing i with
  | zero => rw [Int.natCast_zero,Int.add_zero];rfl
  | succ t ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    rw [Nat.add_comm 2,steps,push,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      Rule30.run,Rule30.step,localRule,
      show j+↑(t+1:Nat)-↑(r+2:Nat)-1=j+↑t-↑(r+2:Nat) by omega,
      show j+↑(t+1:Nat)-↑(r+2:Nat)+1=j+↑t-↑r by omega,
      show j+↑(t+1:Nat)-↑(r+2:Nat)=j+↑t-↑(r+1:Nat) by omega]

theorem carry {s u : Tape} {t q : Nat} (h : atWest x j=s)
    (p : ∀(z : Tape) (n : Nat),2≤n → drop z n=s → drop (steps z t) (n+q)=u) :
    atWest (run x t) (j+↑t-↑q)=u := by
  let n := 2*t+2
  let z := atWest x (j+↑n)
  have e : drop z n=s := by
    rw [←h]
    funext i
    rw [drop,show z=atWest x (j+↑n) by rfl,atWest,atWest,show j+↑n-↑(n+i:Nat)=j-↑i by omega]
  funext i
  have a := congrFun (p z n (by unfold n;omega) e) i
  rwa [drop,show z=atWest x (j+↑n) by rfl,view _ _ _ _ (by unfold n;omega),
    show j+↑n+↑t-↑(n+q+i:Nat)=j+↑t-↑q-↑i by omega] at a

theorem prepared :
    Fits x j (face j (branch b) y) ↔ atWest x j=aligned b (west j y) := by
  constructor
  · intro h
    funext i
    rw [atWest,h _ (by omega),face,aligned,Rec.concat]
    by_cases p : i<14
    · rw [if_neg (by omega),if_pos (by omega),if_pos p,
        show (j-↑i-(j-13)).toNat=13-i by omega]
      exact (head_read b ⟨i,p⟩).symm
    rw [if_pos (by omega),if_neg p,west,atWest,show j-14-↑(i-14:Nat)=j-↑i by omega]
  intro h i l
  have e := congrFun h (j-i).toNat
  rw [atWest,show j-↑(j-i).toNat=i by omega,aligned,Rec.concat] at e
  rw [e,face]
  by_cases p : (j-i).toNat<14
  · rw [if_pos p,if_neg (by omega),if_pos l,show (i-(j-13)).toNat=13-(j-i).toNat by omega]
    exact head_read _ ⟨_,p⟩
  rw [if_neg p,if_pos (by omega),west,atWest,show j-14-↑((j-i).toNat-14:Nat)=i by omega]

theorem loading (h : Fits x j (board j v b y)) :
    atWest x j=aligned b (send (pending v (west (target j v) y))) := by
  have q := prepared.mp h
  rw [stock,west] at q
  have r (s : Tape) : atWest (reflect j s) (j-14)=s := by
    funext i
    rw [atWest,reflect,show (j-14-(j-14-↑i)).toNat=i by omega]
  rw [r] at q
  exact q

theorem marker (h : Fits x j (board j v b y)) :
    run x 6 (j-7)=(!b) ∧
    atWest (run x 6) (j-8)=Renew.adapter .flip (pending v (west (target j v) y)) := by
  have a := loading h
  have p := carry (t:=6) (q:=13) (u:=Rec.concat (fun _ => !b) 1
    (Renew.adapter .flip (pending v (west (target j v) y)))) a (by
      intro z n l d
      obtain ⟨g,w⟩ := expose l d
      funext i
      cases i with
      | zero => exact g
      | succ i =>
        rw [drop,Rec.concat,if_neg (by omega),Nat.add_sub_cancel,
          show n+13+(i+1)=n+14+i by omega]
        exact congrFun w i)
  have u := congrFun p 0
  rw [atWest,show j+↑(6:Nat)-↑(13:Nat)-↑(0:Nat)=j-7 by omega] at u
  refine ⟨u,?_⟩
  rw [show j-8=j+↑(6:Nat)-↑(14:Nat) by omega]
  exact carry a (fun _ _ l d => (expose l d).2)

theorem resume (h : atWest x (j-8)=Renew.adapter .flip (pending v (west (target j v) y)))
    (e : x (j-7)=(!b)) (g : Valid v b) :
    Fits (run x (11+Restart.age v)) (target j v) (face (target j v) (branch (result v b)) y) := by
  apply prepared.mpr
  rw [show target j v=j-7+↑(11+Restart.age v:Nat)-↑(25+Restart.span v:Nat) by
    unfold target ticks width;omega]
  have f : atWest x (j-7)=Rec.concat (fun _ => !b) 1
      (Renew.adapter .flip (pending v (west (target j v) y))) := by
    funext i
    cases i with
    | zero => rw [atWest,Int.natCast_zero,Int.sub_zero,e];rfl
    | succ i =>
      rw [←h,atWest,Rec.concat,if_neg (by omega),Nat.add_sub_cancel,atWest,
        show j-7-↑(i+1:Nat)=j-8-↑i by omega]
  apply carry f
  intro z n l d
  obtain ⟨r,s⟩ := Stage.unpack d
  have m := r 0 (by decide)
  have q := Renew.release l s
  rw [Nat.add_zero] at m
  rw [m,show Renew.Op.flip.eval (!b)=b by cases b <;> rfl] at q
  have a := Restart.execute ⟨by omega,q⟩ g
  have u := leave a
  rw [←steps_add,←steps_add,show 4+(Restart.age v+7)=11+Restart.age v by omega,
    show n+20+Restart.span v+5=n+(25+Restart.span v) by omega] at u
  rw [←show target j v=j-7+↑(11+Restart.age v:Nat)-↑(25+Restart.span v:Nat) by
    unfold target ticks width;omega]
  exact u

theorem execute (h : Fits x j (board j v b y)) (g : Valid v b) :
    Fits (run x (ticks v)) (target j v) (face (target j v) (branch (result v b)) y) := by
  have r := marker h
  rw [show ticks v=6+(11+Restart.age v) by unfold ticks;omega,run_add]
  exact resume r.2 r.1 g

theorem replaced (h : Fits x j (board j v b y)) {c : Bool} (g : Valid v c) :
    Fits (run (put (run x 6) (j-7) (!c)) (11+Restart.age v)) (target j v)
      (face (target j v) (branch (result v c)) y) := by
  apply resume _ (by rw [put,if_pos rfl]) g
  rw [←(marker h).2]
  funext i
  rw [atWest,put,if_neg (by omega),atWest]

end Rule30.LampStop.Quint.RailPort
