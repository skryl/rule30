import Rule30.ForwardLanesInput

/-!
Two tracks between distant receivers on one orbit. A receiver stores
both commands, then uses each of them to choose a bit to update.
The resulting C is read unchanged on the next visit and determines
another write. A controls whether B can receive. The single-site
comparisons are separate from the ordinary evolution.
-/
namespace Rule30.ForwardLanes
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through Edge rays actual flipSite)
open ForwardBroadcast (Line seed start output)

def atLaunch (z : Row) (v : Frame) (b : Block) (k : Nat) :=
  rays z (start v+b.period*k)

def Operates (z : Row) (v : Frame) (b : Block) (k : Nat) :=
  let x := atLaunch z v b k
  let y := atLaunch z v b (k+1)
  let w := load b x
  let m := mid b x
  let u := result b x
  let s := dates b
  Run b x ∧
  high m=(high w).toggle (s.main w.a) ∧
  high u=(high m).toggle (s.other b.power m.a m.b) ∧
  (load b y).c=u.c ∧
  (b.view y (afterAt b)).targets=(b.view y (beforeAt b)).targets.toggle (u.c ^^ s.swap) ∧
  control b y=(!control b x) ∧ lock b y=(control b x ^^ !bias b) ∧
  s.main (load b y).a=(!s.main w.a) ∧
  s.other b.power (load b y).a (load b y).b=(s.other b.power w.a w.b ^^ !b.power)

def Comparisons (z : Row) (v : Frame) (b : Block) (k : Nat) :=
  let x := atLaunch z v b k
  let w := steps x (arrival b (first b))
  let a := b.d+1
  let u := steps x (firstAt b)
  steps w (nextWait b) a=lock b (atLaunch z v b (k+1)) ∧
  steps (flipSite w a) (nextWait b) a=(!steps w (nextWait b) a) ∧
  ∀ n, let q := address b (atLaunch z v b (k+(n+1)))
       directs b u n q ∧ directs b (flipSite u (b.d+2)) n (q ^^ decide (n%2=0))

def Exchange (z : Row) (v : Frame) (s b : Block) (r k : Nat) :=
  let x := atLaunch z v b k
  x=atLaunch z v s (r*k) ∧
  ∀ p, arrival s p<arrival b p ∧ Relay x s b p

def Acceptance (z : Row) (v : Frame) (s b : Block) (k : Nat) :=
  let x := atLaunch z v b k
  lock b x=decide (k%2=1) ∧
  compareAt x s b (first b)=(!control b x) ∧
  compareAt x s b (!first b)=(record b x ^^ decide (k%2=0))

variable {v : Frame} {s b : Block} {x : Tape} {i j t r : Nat}

theorem physical (x : Tape) (v : Frame) (b : Block) (k : Nat) :
    atLaunch (row x) v b k=b.visits (steps x (start v)) k := by
  rw [atLaunch,actual,steps_add]
  rfl

theorem advance (x : Tape) (b : Block) (k n : Nat) :
    b.visits x (k+n)=b.visits (b.visits x k) n := by
  unfold Block.visits Place.visit
  rw [Nat.mul_add,steps_add]

theorem operates (h : Line (output v) b) (a : Through x (seed v) b.d) (k : Nat) :
    Operates (row x) v b k := by
  let w := steps x (start v)
  have m : Through (b.visits w k) b.base b.d := h.active.circuit.retain (h.prepared a) k
  have o := operation h.active m
  have c := commands h.active (h.prepared a) k
  have e : b.visits w (k+1)=steps (b.visits w k) b.period := b.slot.advance _ _
  unfold Operates
  simp only [physical]
  unfold one two state at c
  rw [e] at c ⊢
  exact ⟨o,o.2.2.1.2.2.1,o.2.2.1.2.2.2.1,saved h.active m,use h.active m,
    control_next h.active m,gate_next h m,c⟩

theorem comparisons (h : Line (output v) b) (a : Through x (seed v) b.d) (k : Nat) :
    Comparisons (row x) v b k := by
  let w := steps x (start v)
  have m : Through (b.visits w k) b.base b.d := h.active.circuit.retain (h.prepared a) k
  have e : b.visits w (k+1)=steps (b.visits w k) b.period := b.slot.advance _ _
  have f := change_gate h (b.visits w k)
  unfold Comparisons
  simp only [physical]
  rw [e]
  refine ⟨f.1,f.2,?_⟩
  intro n
  rw [advance]
  exact change_B h.active m n

theorem Link.exchange (h : Link (output v) s b r) (a : Through x (seed v) b.d) (k : Nat) :
    Exchange (row x) v s b r k := by
  have m : Through (b.visits (steps x (start v)) k) b.base b.d :=
    h.recv.active.circuit.retain (h.recv.prepared a) k
  unfold Exchange
  simp only [physical]
  refine ⟨h.clock _ _,?_⟩
  intro p
  have := (h.path p).2
  have := (shape h.recv p).2.2
  exact ⟨by omega,h.relay m p⟩

theorem Link.acceptance (h : Link (output v) s b r) (k : Nat) :
    Acceptance (row (seed v)) v s b k := by
  unfold Acceptance
  rw [physical,ForwardBroadcast.start,ForwardBroadcast.source,←h.recv.base]
  exact ⟨alternating h.recv k,h.accept k⟩

/-- The same finite row has infinitely many changing stations. Each
one is also a sender to every sufficiently distant later station. -/
theorem growing (v : Frame) :
    Edge (seed v) 416 ∧ ∀ i,
      let z := row (seed v)
      let s := ForwardBroadcast.station (output v) i
      ForwardBroadcast.endAt (ForwardBroadcast.message v)+12802+i≤s.d ∧
      (∀ k, Operates z v s k ∧ Comparisons z v s k ∧
        address s (atLaunch z v s (k+stride s))=(!address s (atLaunch z v s k)) ∧
        ∀ t, s.memory s.base (k+1) t=s.forward t (s.memory s.base k t) ∧
          s.backward t (s.memory s.base (k+1) t)=s.memory s.base k t) ∧
      ∀ j t, 2≤t → i+t+1≤j →
        let b := ForwardBroadcast.station (output v) j
        s.d+t≤b.d ∧ ∃ r, Link (output v) s b r ∧
          ∀ k, Exchange z v s b r k ∧ Acceptance z v s b k := by
  refine ⟨ForwardBroadcast.seed_edge v,?_⟩
  intro i
  obtain ⟨h,w⟩ := ForwardBroadcast.locate (output v) i
  refine ⟨w,?_,?_⟩
  · intro k
    refine ⟨operates h (fun _ _ => rfl) k,comparisons h (fun _ _ => rfl) k,?_,
      h.active.memory (fun _ _ => rfl) k⟩
    rw [physical,physical,ForwardBroadcast.start,ForwardBroadcast.source,←h.base]
    exact changing_address h.active h.edge k
  intro j t d e
  obtain ⟨l,r,a⟩ := connect (output v) d e
  exact ⟨l,r,a,fun k => ⟨a.exchange (fun _ _ => rfl) k,a.acceptance k⟩⟩

/-- At one selected station set both choices and both payloads
independently. The incoming links from all earlier stations and the
subsequent autonomous operations remain valid. -/
theorem initialized (v : Frame) (j : Nat) (f g : Bool) (d : Pair) (e : Bool) :
    let b := ForwardBroadcast.station (output v) j
    let x := compile v b (request b f g d e)
    let z := row x
    let y := atLaunch z v b 0
    (∀ l, b.d+5<l → x l=false) ∧
    high (load b y)=d ∧ high (mid b y)=d.toggle f ∧
    high (result b y)=(d.toggle f).toggle g ∧
    (load b (atLaunch z v b 1)).c=((d.toggle f).toggle g).left ∧
    (∀ k, Operates z v b k ∧ Comparisons z v b k) ∧
    ∀ i, i+3≤j →
      let s := ForwardBroadcast.station (output v) i
      ∃ r, Link (output v) s b r ∧ ∀ k, Exchange z v s b r k := by
  have h := (ForwardBroadcast.locate (output v) j).1
  have p := (programmed h (request (ForwardBroadcast.station (output v) j) f g d e)).1
  obtain ⟨_,_,a,c,w,l⟩ := choices_ok h f g d e
  refine ⟨finite _ _ _,?_,?_,?_,?_,fun k => ⟨operates h p k,comparisons h p k⟩,?_⟩
  · rw [physical,Block.visits,Place.visit,Nat.mul_zero,steps]
    exact a
  · rw [physical,Block.visits,Place.visit,Nat.mul_zero,steps]
    exact c
  · rw [physical,Block.visits,Place.visit,Nat.mul_zero,steps]
    exact w
  · rw [physical,Block.visits,Place.visit,Nat.mul_one]
    exact l
  intro i u
  obtain ⟨_,r,q⟩ := connect (output v) (Nat.le_refl 2) u
  exact ⟨r,q,q.exchange p⟩

end Rule30.ForwardLanes
