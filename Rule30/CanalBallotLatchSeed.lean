import Rule30.CanalBallotLatchCode
import Rule30.CanalBallotRepairRaw

/-! The two inputs arrive on a common natural substrate. The second
control is at S+13. The first is held at S+6. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
open Screen (Seen)
set_option Elab.async false
set_option maxRecDepth 6200

def board (b : Int) (a v : Bool) : Row := fun j =>
  if j=b+6 then a else if j=b+14 then v else
  Poll.sea b 11 j ^^ decide (j=b+2 ∨ j=b+3 ∨ j=b+5 ∨ j=b+8 ∨ j=b+12)
def Seed (x : Row) (b : Int) (a v : Bool) := ∀j≤b+320,x j=board b a v j

def frontRow (x : Row) (s : Int) (e : Bool) := Gate.switch (run x 223) (s+13) e
def path (x : Row) (s : Int) (e : Bool) (i : Nat) :=
  if i<223 then run x i else run (frontRow x s e) (i-223)

variable {x y : Row} {b s : Int} {a v e : Bool} {k n i t : Nat}

theorem direct (b : Int) (a v : Bool) : Seed (board b a v) b a v := fun _ _ => rfl

theorem genuine (x : Row) (s : Int) : path x s false=run x := by
  funext i
  rw [path,frontRow,Gate.ordinary,←run_add]
  split
  · rfl
  rw [show 223+(i-223)=i by omega]

theorem changed (x : Row) (s : Int) :
    path x s true=Repair.intervene x 223 (s+13) := rfl

theorem after223 (x : Row) (s : Int) (e : Bool) (i : Nat) :
    path x s e (223+i)=run (frontRow x s e) i := by
  rw [path,if_neg (by omega),Nat.add_sub_cancel_left]

theorem later (x : Row) (s : Int) (e : Bool) (l : 223≤t) (i : Nat) :
    path x s e (t+i)=run (path x s e t) i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_assoc,after223,after223,run_add]

set_option maxHeartbeats 6500000 in
private theorem table : ∀a v : Bool,∀i : Fin 320,
    (data a v).testBit i.val=(if i.val=5 then a else if i.val=13 then v else
      ground 11 (532-i.val) ^^ decide
        (i.val=1 ∨ i.val=2 ∨ i.val=4 ∨ i.val=7 ∨ i.val=11)) := by decide +kernel

theorem Seed.initial (h : Seed x b a v) : Seen x b 11 320 (data a v) := by
  constructor
  · intro i
    rw [h _ (by omega),board,if_neg (by omega),if_neg (by omega),
      decide_eq_false (by omega),Bool.xor_false,Poll.seaLower]
  intro i l
  rw [table a v ⟨i,l⟩,h _ (by omega),board,Poll.sea,
    show ((b-(b+1+↑i))%533).toNat=532-i by omega]
  simp only [show b+1+↑i=b+6 ↔ i=5 by omega,show b+1+↑i=b+14 ↔ i=13 by omega,
    show b+1+↑i=b+2 ↔ i=1 by omega,show b+1+↑i=b+3 ↔ i=2 by omega,
    show b+1+↑i=b+5 ↔ i=4 by omega,show b+1+↑i=b+8 ↔ i=7 by omega,
    show b+1+↑i=b+12 ↔ i=11 by omega]

theorem Seed.begin (h : Seed x b a v) : Gate.Match x (b-41) 361 12 (bank a v) := by
  have r := Train.slide (r:=12) (w:=0xb43a3761b3) h.initial (by decide +kernel) (by decide)
  cases a <;> cases v <;> exact Junction.matchOf r

theorem Seed.before (h : Seed x b a v) :
    trace x (b-41) 12 223 ∧ Gate.Match (run x 223) (b-41) 138 235 (front a v) :=
  h.begin.play (earlierInput a v).1 (by decide)

theorem Seed.second (h : Seed x b a v) (e : Bool) :
    Gate.Match (frontRow x (b-41) e) (b-41) 138 235 (contact a v e) := by
  have w := h.before.2.edited 12 e
  rw [show b-41+1+↑(12:Nat)=b-41+13 by omega] at w
  exact w

theorem Seed.ready (h : Seed x b a v) (e : Bool) :
    Ready (frontRow x (b-41) e) (b-41) a (v ^^ e) := by
  have z := Junction.low (h.second e) (by decide) (incoming a v e).1
  exact ⟨z.1.phase (by decide),z.2⟩

theorem Seed.held (h : Seed x b a v) (e : Bool) (l : i<4) :
    path x (b-41) e (lap i) (b-41+6)=a ∧
    (a=true → Seen (path x (b-41) e (lap i)) (b-41) 10 12 (present i)) := by
  have u : lap i<223 := by unfold lap;omega
  have g := (h.begin.play (initialPart (k:=lap i) (earlierInput a v).1 (by omega)) (by omega)).2
  obtain ⟨p,r⟩ := stored a v ⟨i,l⟩
  rw [path,if_pos u]
  constructor
  · rw [show b-41+6=b-41+1+↑(5:Nat) by omega,g.read (by omega)]
    exact p
  intro a
  have y := Junction.low g (by omega) (r a)
  exact ⟨y.1.phase (by unfold lap;omega),y.2⟩

def history (a : Bool) (i : Nat) :=
  if i<223 then (Gate.advance i 12 (bank a false)).testBit 5
  else (prior a).testBit (i-223)

theorem Seed.prior (h : Seed x b a v) (e : Bool) (l : i<232) :
    path x (b-41) e i (b-41+6)=history a i := by
  by_cases t : i<223
  · have g := (h.begin.play (initialPart (k:=i) (earlierInput a v).1 (by omega)) (by omega)).2
    rw [path,if_pos t,history,if_pos t,show b-41+6=b-41+1+↑(5:Nat) by omega,g.read (by omega)]
    exact sameAt (earlierInput a v).2 t
  rw [path,if_neg t,history,if_neg t]
  exact (h.ready e).pre (by omega)

theorem Seed.contact (h : Seed x b a v) (e : Bool) :
    let y := path x (b-41) e
    y 223 (b-41+6)=a ∧ y 223 (b-41+13)=(!(v ^^ e)) ∧
      y 232 (b-41+6)=result a v e := by
  have z := h.ready e
  exact ⟨z.raw.1,z.raw.2,z.write.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
