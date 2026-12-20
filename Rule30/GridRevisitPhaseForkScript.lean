import Rule30.GridRevisitPhaseForkChain

/-!
Install a variable-length conditional load program and an independent
first-query source. Each issued arm adds 34 ticks, independently of
the number or contents of skipped records. The charge accumulates
on the same pulse that carries the current Boolean state.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Fetch
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)

def records : List Job → Nat
  | [] => 0
  | e::v => e.count + records v

def space (v : List Job) := 1194*v.length+12226*records v

def value (d : Bool) : List Job → Bool
  | [] => d
  | e::v => value (e.eval d) v

def charge (d : Bool) : List Job → Nat
  | [] => 0
  | e::v => (!d).toNat + charge (e.eval d) v

def elapsed (d : Bool) (v : List Job) := 9180*records v+871*v.length+34*charge d v

def place (x : Row) (j : Int) (p : Nat) : List Job → Row
  | [] => x
  | e::v => fun r =>
    if j≤r then x r
    else if j-1194≤r then (body true p).testBit (r-(j-1194)).toNat
    else if e.finish j≤r then (bits e.tiles (p+13)).testBit (r-e.finish j).toNat
    else place x (e.finish j) (p+13) v r

def source (j : Int) (v : List Job) := j+↑(space v)
def install (j : Int) (x : Row) (q w : Bits) (v : List Job) :=
  launch (source j v) (place x (source j v) 24 v) q w

variable {x : Row} {j : Int} {p t k : Nat} {d : Bool} {e : Job} {u v : List Job}

theorem space_cons (e : Job) (v : List Job) : space (e::v)=1194+e.size+space v := by
  simp only [space,Job.size,List.length_cons,records]
  omega

theorem elapsed_cons (e : Job) (v : List Job) (d : Bool) :
    elapsed d (e::v)=e.cost d+elapsed (e.eval d) v := by
  simp only [elapsed,List.length_cons,records,charge,Job.cost]
  omega

theorem Chain.arrive (h : Chain x j p v) (a : Signal x j p t d) :
    Signal x (j-↑(space v)) (p+13*v.length) (t+elapsed d v) (value d v) := by
  induction v generalizing j p t d with
  | nil => simpa [space,records,elapsed,value,charge] using a
  | cons e v ih =>
    have y := h.step a
    rw [Chain] at h
    have z := ih h.2.2 y
    rw [space_cons,elapsed_cons,value,List.length_cons,
      show j-↑(1194+e.size+space v:Nat)=e.finish j-↑(space v) by unfold Job.finish;omega,
      show p+13*(v.length+1)=p+13+13*v.length by omega,←Nat.add_assoc]
    exact z

theorem Chain.idle (h : Chain x j p v) (a : Idle x j p t) :
    Idle x (j-↑(space v)) (p+13*v.length) t := by
  induction v generalizing j p with
  | nil => simpa [space,records] using a
  | cons e v ih =>
    rw [Chain] at h
    have z := ih h.2.2 (Stock.after (e:=e) h.2.1 (previous h.1 a)).2
    rw [space_cons,List.length_cons,
      show j-↑(1194+e.size+space v:Nat)=e.finish j-↑(space v) by unfold Job.finish;omega,
      show p+13*(v.length+1)=p+13+13*v.length by omega]
    exact z

theorem placed (x : Row) (j : Int) (p : Nat) (v : List Job) :
    Chain (place x j p v) j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons e v ih =>
    rw [Chain,Cold]
    refine ⟨⟨?_,trivial⟩,?_,(ih _ _).congr ?_⟩
    · intro i l
      change i<1194 at l
      rw [show span true=1194 by rfl,place]
      dsimp only
      rw [if_neg (by omega),if_pos (by omega),
        show (j-↑(1194:Nat)+↑i-(j-1194)).toNat=i by omega]
    · intro i l
      rw [e.bounds.1] at l
      rw [e.bounds.1,place]
      dsimp only
      rw [if_neg (by omega),if_neg (by omega),
        if_pos (by unfold Job.finish;omega),
        show (j-1194-↑e.size+↑i-e.finish j).toNat=i by unfold Job.finish;omega]
    intro i l
    rw [place]
    dsimp only
    rw [if_neg (by unfold Job.finish at l;omega),
      if_neg (by unfold Job.finish at l;omega),if_neg (by omega)]

theorem untouched (x : Row) (j : Int) (p : Nat) (v : List Job) (i : Int)
    (l : i<j-↑(space v)) : place x j p v i=x i := by
  induction v generalizing j p with
  | nil => rfl
  | cons e v ih =>
    rw [space_cons] at l
    rw [place]
    dsimp only
    rw [if_neg (by omega),if_neg (by omega),if_neg (by unfold Job.finish;omega)]
    exact ih _ _ (by unfold Job.finish;omega)

theorem west (j : Int) (x : Row) (q w : Bits) (v : List Job) (i : Int) (l : i<j) :
    install j x q w v i=x i := by
  rw [install,Fork.west _ _ _ _ _ (by unfold source;omega)]
  exact untouched _ _ _ _ _ (by unfold source;omega)

theorem east (j : Int) (x : Row) (q w : Bits) (v : List Job) (n : Nat)
    (h : ∀i,n≤i → q i=false ∧ w i=false) (r : Int) (l : home (source j v) (n+1)≤r) :
    install j x q w v r=(record false).testBit ((r-(source j v+3159)).toNat%12226) :=
  Fork.east _ _ _ _ n h r l

theorem mounted (j : Int) (x : Row) (q w : Bits) (v : List Job) :
    Chain (install j x q w v) (source j v) 24 v :=
  (placed x _ _ _).congr (fun i l => (Fork.west _ _ _ _ i l).symm)

theorem input (j : Int) (x : Row) (w : Bits) (v : List Job) {q : Bits}
    (h : Delay.Latch.First q k) :
    Signal (install j x q w v) (source j v) 24 (11826+9180*k) (w k) :=
  Fork.active _ _ _ h

theorem deliver (j : Int) (x : Row) (w : Bits) (v : List Job) {q : Bits}
    (h : Delay.Latch.First q k) :
    Signal (install j x q w v) j (24+13*v.length)
      (11826+9180*(k+records v)+871*v.length+34*charge (w k) v) (value (w k) v) := by
  have z := (mounted j x q w v).arrive (input j x w v h)
  rw [show source j v-↑(space v)=j by unfold source;omega,
    show 11826+9180*k+elapsed (w k) v=
      11826+9180*(k+records v)+871*v.length+34*charge (w k) v by unfold elapsed;omega] at z
  exact z

theorem active (j : Int) (x : Row) (w : Bits) (v : List Job) {q : Bits}
    (h : Delay.Latch.First q k) (l : v.length%34=0) :
    Signal (install j x q w v) j 24
      (11826+9180*(k+records v)+871*v.length+34*charge (w k) v) (value (w k) v) :=
  (deliver j x w v h).rephase (by omega)

theorem absent (j : Int) (x : Row) (w : Bits) (v : List Job) {q : Bits}
    (h : ∀i,q i=false) (l : v.length%34=0) (t : Nat) :
    Border (frame (install j x q w v) t) j (24+t) := by
  have z := (mounted j x q w v).idle (t:=t+1) (fun i _ => Fork.absent _ _ _ h i)
  rw [show source j v-↑(space v)=j by unfold source;omega] at z
  exact (z t (by omega)).rephase (by omega)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Fetch
