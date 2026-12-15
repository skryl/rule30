import Rule30.DoubleTapeThreeDelimiter

/-!
An eight-key encoding of every trit map. The pair (0,1) occurs at
the beginning of each map and nowhere else, including across joins.
One fixed contiguous detector gives the exact all-tick trace of
visits to a requested state. The source in the Simulation interface
consumes an instruction stream; the state is its only mutable register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Sync
set_option Elab.async false

def number (a b c : State) :=
  [1449,1179,1140,1303,1060,972,1359,1089,1059,990,1366,1093,1161,1457,
    1184,1080,1350,993,792,1092,1365,1053,1082,1352,1134,1182,1455][index a b c]!
def key (w i : Nat) : Key := ⟨(w/3^(7-i))%3,by omega⟩
def opcode (f : Map) (i : Nat) := key (number (f 0) (f 1) (f 2)) i
def stream (p : Program) : Script := fun i => opcode (p (i/8)) (i%8)

private def eight (w : Nat) (q : State) :=
  next (key w 7) (next (key w 6) (next (key w 5) (next (key w 4)
    (next (key w 3) (next (key w 2) (next (key w 1) (next (key w 0) q)))))))

private theorem table (a b c q : State) :
    eight (number a b c) q=(if q=0 then a else if q=1 then b else c) := by
  decide +revert +kernel

private theorem pair (a b c : State) (i : Fin 8) :
    let w := number a b c
    ((key w i.val=0 ∧ key w ((i.val+1)%8)=1) ↔ i.val=0) ∧ key w 0=0 := by
  decide +revert +kernel

theorem delimiter (p : Program) (i : Nat) :
    (stream p i=0 ∧ stream p (i+1)=1) ↔ i%8=0 := by
  have a (f : Map) (j : Nat) (lt : j<8) :
      ((opcode f j=0 ∧ opcode f ((j+1)%8)=1) ↔ j=0) ∧ opcode f 0=0 :=
    pair (f 0) (f 1) (f 2) ⟨j,lt⟩
  rw [stream,stream]
  by_cases z : i%8=7
  · rw [show (i+1)%8=0 by omega,(a _ 0 (by decide)).2,z]
    simp
  rw [show (i+1)/8=i/8 by omega,show (i+1)%8=(i%8+1)%8 by omega]
  exact (a _ _ (by omega)).1

theorem block (p : Program) (q : State) (n : Nat) :
    state (stream p) q (8*n+8)=p n (state (stream p) q (8*n)) := by
  have atKey (i : Nat) (lt : i<8) : stream p (8*n+i)=opcode (p n) i := by
    rw [stream,show (8*n+i)/8=n by omega,show (8*n+i)%8=i by omega]
  rw [state,state,state,state,state,state,state,state,
    atKey 7 (by decide),atKey 6 (by decide),atKey 5 (by decide),atKey 4 (by decide),
    atKey 3 (by decide),atKey 2 (by decide),atKey 1 (by decide),
    show stream p (8*n)=opcode (p n) 0 from atKey 0 (by decide)]
  let f := p n
  let r := state (stream p) q (8*n)
  refine (table (f 0) (f 1) (f 2) r).trans ?_
  change (if r=0 then f 0 else if r=1 then f 1 else f 2)=f r
  exact (show ∀ a : State, (if a=0 then f 0 else if a=1 then f 1 else f 2)=f a by
    intro a
    rcases (show ∀ b : State, b=0 ∨ b=1 ∨ b=2 by decide) a with rfl|rfl|rfl <;> rfl) r

theorem state_eq (p : Program) (q : State) (n : Nat) :
    state (stream p) q (8*n)=eval p q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,block,ih,eval]

variable {x : Row} {p : Program} {q : State}

theorem exact_time (h : Live x (stream p) 0 q) (z : State) (t : Nat) :
    (bell z).fires (run x t) ↔ ∃ n, t=3232*n ∧ eval p q n=z := by
  rw [h.bell]
  constructor
  · rintro ⟨i,rfl,a,b,e⟩
    have v := (delimiter p i).mp ⟨a,b⟩
    refine ⟨i/8,by omega,?_⟩
    rw [←state_eq,show 8*(i/8)=i by omega,e]
  rintro ⟨n,rfl,e⟩
  obtain ⟨a,b⟩ := (delimiter p (8*n)).mpr (by omega)
  exact ⟨8*n,by omega,a,b,(state_eq p q n).trans e⟩


/-- Two lookahead commands suffice for all detector queries up to
and including the requested final boundary on a finite patch. -/
theorem finite {n t : Nat} (h : Patch x (stream p) q (8*n+2)) (le : t≤3232*n)
    (z : State) :
    (bell z).fires (run x t) ↔ ∃ j, t=3232*j ∧ eval p q j=z := by
  obtain ⟨y,a,e⟩ := h.complete
  have same (i : Int) (lo : -407≤i) : run x t i=run y t i := by
    have v := Ruler.same e t (i-↑t) (by omega)
    rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at v
  rw [←exact_time a]
  constructor
  · intro f i
    rw [←same _ (by change -407≤ -407+(i.val:Int);omega),f i]
  intro f i
  rw [same _ (by change -407≤ -407+(i.val:Int);omega),f i]

theorem periodic (p : Program) (q : State) (a d : Nat) (pos : 0<d)
    (e : ∀ j, p (a+d+j)=p (a+j)) :
    Pulse.eventuallyRepeats (input (stream p) q) := by
  apply (input.live (stream p) q).periodic (8*a) (8*d) (by omega)
  intro j
  rw [stream,stream,show (8*a+8*d+j)/8=a+d+j/8 by omega,
    show (8*a+j)/8=a+j/8 by omega,e,show (8*a+8*d+j)%8=(8*a+j)%8 by omega]

def drop (p : Program) : Program := fun i => p (1+i)

private theorem suffix (p : Program) : tape (stream p) 8=tape (stream (drop p)) 0 := by
  have same (n i : Nat) : build (stream p) (8+i) n=build (stream (drop p)) i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [build,build,show 8+i+1=8+(i+1) by omega,ih,stream,stream,
        show (8+i)/8=1+i/8 by omega,show (8+i)%8=i%8 by omega,drop]
  funext j
  exact congrFun (same _ 0) j

theorem step (h : Live x (stream p) 0 q) :
    Live (run x 3232) (stream (drop p)) 0 (p 0 q) := by
  have a := h.advance (8*1)
  rw [state_eq,eval,eval] at a
  exact ⟨by rw [←suffix];exact a.1,a.2⟩

abbrev Source := Program × State
def advance (c : Source) : Source := (drop c.1,c.1 0 c.2)
def done (z : State) (c : Source) := c.2=z

def simulation (z : State) : Simulation advance (done z) (bell z) where
  Rel c y := Live y (stream c.1) 0 c.2
  finish := by
    intro c y h e
    exact ⟨0,(exact_time h z 0).mpr ⟨0,rfl,e⟩⟩
  advance := by
    intro c y h ne
    refine ⟨3232,by decide,step h,?_⟩
    intro j lt hit
    obtain ⟨n,rfl,e⟩ := (exact_time h z j).mp hit
    rw [show n=0 by omega,eval] at e
    exact ne e

theorem correct (p : Program) (q z : State) :
    Halts advance (done z) (p,q) ↔ (bell z).eventually (input (stream p) q) :=
  (simulation z).correct (input.live (stream p) q)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Sync
