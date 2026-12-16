import Rule30.CanalBallotJunctionSeed

/-! A nine-tick conditional veto on a stationary column. The two
negative branches are absorbing under arbitrary eastern continuations.
The same site is an input to and the output of this transition. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
open Screen (Seen)
open Plan.Packed (join)
set_option Elab.async false
set_option maxRecDepth 5800
set_option maxHeartbeats 6000000

def word (a v : Bool) : Nat := (if a then 0x7e6 else 0x546)+((!v).toNat <<< 12)
def Ready (x : Row) (s : Int) (a v : Bool) := Seen x s 1 13 (word a v)
def extend (a v : Bool) (j : Fin 16) := join 1 13 (word a v) j.val

variable {x : Row} {s : Int} {a v : Bool} {t k : Nat}

private theorem fill (x : Row) (j : Int) :
    ∃w : Fin 16, Packet.Has x j 4 w.val := by
  let pack (a b c d : Bool) : Fin 16 :=
    ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat)%16,by omega⟩
  have exist : ∀a b c d : Bool,∀i : Fin 4,(pack a b c d).val.testBit i.val=
      (if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d) :=
    by unfold pack;decide +kernel
  have r := exist (x (j+0)) (x (j+1)) (x (j+2)) (x (j+3))
  refine ⟨pack (x (j+0)) (x (j+1)) (x (j+2)) (x (j+3)),fun i h => ?_⟩
  rw [r ⟨i,h⟩]
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with e|e|e|e <;> subst i <;> rfl

private theorem table : ∀a v : Bool,∀j : Fin 16,
    let z := extend a v j
    let f := Gate.advance 9 1 z
    Gate.toward 9 1 z f=true ∧ f.testBit 5=(a && !v) ∧
    ((a && !v)=false → inspect sleeps 6 1 z=true) := by decide +kernel

theorem Ready.full (h : Ready x s a v) :
    ∃j : Fin 16, Gate.Match x s 17 1 (extend a v j) := by
  obtain ⟨w,r⟩ := fill x (s+1+↑(13:Nat))
  exact ⟨w,Junction.matchOf ⟨h.1,h.2.append r⟩⟩

theorem Ready.raw (h : Ready x s a v) : x (s+6)=a ∧ x (s+13)=(!v) := by
  rw [show s+6=s+1+↑(5:Nat) by omega,show s+13=s+1+↑(12:Nat) by omega,
      Train.low (show Seen x s 1 13 (word a v) from h) (by decide),
      Train.low (show Seen x s 1 13 (word a v) from h) (by decide)]
  cases a <;> cases v <;> decide +kernel

theorem Ready.write (h : Ready x s a v) :
    trace x s 1 9 ∧ run x 9 (s+6)=(a && !v) := by
  obtain ⟨j,r⟩ := h.full
  obtain ⟨m,w,_⟩ := table a v j
  obtain ⟨l,d⟩ := r.play m (by decide)
  rw [show s+6=s+1+↑(5:Nat) by omega,d.read (by decide),w]
  exact ⟨l,rfl⟩

def prior (a : Bool) : Nat := if a then 0xcb else 0xfe

private theorem earlier : ∀a v : Bool,∀j : Fin 16,∀i : Fin 9,
    let z := extend a v j
    let f := Gate.advance i.val 1 z
    Gate.toward i.val 1 z f=true ∧ f.testBit 5=(prior a).testBit i.val := by decide +kernel

theorem Ready.pre (h : Ready x s a v) (l : k<9) :
    run x k (s+6)=(prior a).testBit k := by
  obtain ⟨j,r⟩ := h.full
  obtain ⟨m,w⟩ := earlier a v j ⟨k,l⟩
  have z := (r.play m (by dsimp;omega)).2
  rw [show s+6=s+1+↑(5:Nat) by omega,z.read (by dsimp;omega)]
  exact w

theorem Ready.close (h : Ready x s a v) (l : (a && !v)=false) :
    trace x s 1 6 ∧ Locked (run x 6) s 7 := by
  obtain ⟨j,r⟩ := h.full
  exact r.lock ((table a v j).2.2 l) (by decide)

theorem closed (h : Locked x s t) (k : Nat) : Locked (run x k) s (t+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [run,←Nat.add_assoc]
    exact ih.step.2

theorem low (h : Locked x s t) (l : t%13=10) : x (s+6)=false := by
  obtain ⟨_,z,g,r⟩ := h
  rw [l] at g
  have e : ∀i∈safe 10,i.testBit 5=false := by decide +kernel
  rw [show s+6=s+1+↑(5:Nat) by omega,←r 5 (by decide),e _ g]

theorem Ready.blocked (h : Ready x s a v) (l : (a && !v)=false) :
    Off x s ∧ ∀k : Nat, run x (9+13*k) (s+6)=false := by
  obtain ⟨r,g⟩ := h.close l
  refine ⟨r.off g.forever,fun k => ?_⟩
  rw [show 9+13*k=6+(3+13*k) by omega,run_add]
  exact low (closed g _) (by omega)

theorem erase (h : Seen x s 10 12 (if v then 0x574 else 0x974)) :
    let y := Gate.switch x (s+6) true
    x (s+6)=true ∧ Off y s ∧ ∀k : Nat,run y (13*k) (s+6)=false := by
  have a := (Junction.matchOf h).edited 5 true
  have e : x (s+6)=true := by
    rw [show s+6=s+1+↑(5:Nat) by omega,Train.low h (by decide)]
    cases v <;> decide +kernel
  rw [show s+1+↑(5:Nat)=s+6 by omega] at a
  obtain ⟨g,l⟩ := a.lock (n:=1) (by cases v <;> decide +kernel) (by decide)
  refine ⟨e,g.off l.forever,fun k => ?_⟩
  cases k with
  | zero =>
    change Gate.switch x (s+6) true (s+6)=false
    simp [Gate.switch,e]
  | succ k =>
    rw [show 13*(k+1)=1+(12+13*k) by omega,run_add]
    exact low (closed l _) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
