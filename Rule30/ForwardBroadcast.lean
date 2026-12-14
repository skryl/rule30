import Rule30.ForwardBroadcastInput

/-!
A computed high bit from a two-stage addressed write controls other
writes at unbounded distances. Each receiver uses its just-written
data to update a third bit. That bit returns and controls another
address on the next visit. All dates belong to the same orbit.
-/
namespace Rule30.ForwardBroadcast
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through Edge rays actual flipSite)

def home (z : Row) (b : Block) (k t : Nat) := frame (rays z (b.period*k+t)) 63
def remote (z : Row) (v : Frame) (b : Block) (k t : Nat) :=
  frame (rays z (b.period*k+start v+t)) b.d
def choice (z : Row) (v : Frame) (b : Block) (k : Nat) :=
  (planFor b).address (remote z v b k (loadAt b)).low

def Operation (z : Row) (v : Frame) (b : Block) (k : Nat) :=
  let u := home z b k
  let f := remote z v b k
  let g := remote z v b (k+1)
  let s := planFor b
  let w := f (writeAt b)
  let r := f (resultAt b)
  (u 0).low=v.low ∧ u 6=written v ∧ u 26=output v ∧
  (u 6).data=(u 0).data.toggle (u 0).raw.a ∧
  (u 26).targets=(u 6).targets.toggle (!((u 6).data.get (u 0).raw.a)) ∧
  (u 26).e=message v ∧
  w.low=s.written (f (loadAt b)).low ∧
  r.low=s.compute b.power w.low ∧
  (g (loadAt b)).low=r.low ∧
  (g (afterAt b)).targets=(g (beforeAt b)).targets.toggle (r.raw.c ^^ s.swap)

def Comparisons (z : Row) (v : Frame) (b : Block) (k : Nat) :=
  let x := rays z (b.period*k+26)
  let f := readAt (output v) b x
  let g := readAt (output v) b (flipSite x 68)
  let s := planFor b
  let w := rays z (b.period*k+start v+writeAt b)
  let r := rays z (b.period*k+start v+resultAt b)
  let y := flipSite w (b.d+2)
  let c := (b.view w (resultAt b-writeAt b)).raw.c
  g s.load=f s.load ∧ g s.write=(f s.write).reprogram ∧
  (g s.result).c=(!(f s.result).c) ∧
  (∀ t, t≤2128 → readAt (output v) b (flipSite x 67) t=f t) ∧
  (b.view y (resultAt b-writeAt b)).raw.c=(!c) ∧
  Chosen b w (writeAt b) 0 (c ^^ s.swap) ∧
  Chosen b y (writeAt b) 0 (!(c ^^ s.swap)) ∧
  ∀ n, let q := (b.view r (later b n)).raw.c ^^ s.swap
       Chosen b r (resultAt b) n q ∧ Chosen b (flipSite r (b.d+3)) (resultAt b) n (!q)

variable {v : Frame} {b : Block} {x : Tape}

theorem home_at (x : Tape) (b : Block) (k t : Nat) :
    home (row x) b k t=frame (steps (b.visits x k) t) 63 := by
  rw [home,actual,steps_add]
  rfl

theorem remote_at (x : Tape) (v : Frame) (b : Block) (k t : Nat) :
    remote (row x) v b k t=b.view (b.visits (steps x (start v)) k) t := by
  rw [remote,actual,steps_add,steps_add,commute x]
  rfl

theorem Line.physical (h : Line (output v) b) (a : Through x (seed v) b.d) (k : Nat) :
    Operation (row x) v b k := by
  have p := h.generated a k
  have r := operation h.active (h.active.circuit.retain (h.prepared a) k)
  have t := use h.active (h.prepared a) k
  unfold Operation
  simp only [home_at,remote_at]
  refine ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2,
    r.1,?_,t.1,t.2⟩
  exact r.2.1.trans (((planFor b).computed _ _).symm.trans
    (congrArg ((planFor b).compute b.power) r.1.symm))

theorem Line.diagnostics (h : Line (output v) b) (a : Through x (seed v) b.d) (k : Nat) :
    Comparisons (row x) v b k := by
  have p := h.sent a k
  have t : Through (steps x (b.period*k+start v)) b.base b.d := by
    rw [steps_add,commute]
    exact h.active.circuit.retain (h.prepared a) k
  have j := h.changed p
  have r := change_B h.active (t.time (writeAt b))
  unfold Comparisons
  simp only [actual,steps_add x (b.period*k) 26,steps_add x (b.period*k+start v)]
  exact ⟨j.1,j.2.1,j.2.2,h.kept p,r.1,r.2.1,r.2.2,
    change_C h.active (t.time (resultAt b))⟩

/-- All the changing addresses, including the infinitely many beyond
any prescribed bound, occur on the same 417-cell initial row. -/
theorem growing (v : Frame) :
    Edge (seed v) 416 ∧ ∀ i,
      let b := station (output v) i
      endAt (message v)+12802+i≤b.d ∧ contact (output v) b+2128<b.period ∧
      ∀ k, Operation (row (seed v)) v b k ∧ Comparisons (row (seed v)) v b k ∧
        choice (row (seed v)) v b (k+stride b)=(!choice (row (seed v)) v b k) ∧
        ∀ t, b.memory b.base (k+1) t=b.forward t (b.memory b.base k t) ∧
          b.backward t (b.memory b.base (k+1) t)=b.memory b.base k t := by
  refine ⟨seed_edge v,?_⟩
  intro i
  let b := station (output v) i
  obtain ⟨h,a⟩ := locate (output v) i
  refine ⟨a,h.time,?_⟩
  intro k
  refine ⟨h.physical (fun _ _ => rfl) k,h.diagnostics (fun _ _ => rfl) k,?_,
    h.active.memory (fun _ _ => rfl) k⟩
  rw [choice,choice,remote_at,remote_at,show steps (seed v) (start v)=b.base from source v]
  exact changing_address h.active h.edge k

/-- Independent settings of the two first destinations and the initial
target contents at any one chosen receiver. Its controller still
executes the two writes that produce the long-range command. -/
theorem initialized (v : Frame) (i : Nat) (f g : Bool) (d : Pair) :
    let b := station (output v) i
    let x := compile v b (request b f g d)
    let z := row x
    (∀ j, b.d+5<j → x j=false) ∧
    (remote z v b 0 (beforeAt b)).targets=d ∧ choice z v b 0=f ∧ choice z v b 1=g ∧
    ∀ k, Operation z v b k ∧ Comparisons z v b k := by
  let b := station (output v) i
  have h := (locate (output v) i).1
  have a := (programmed h (request b f g d)).1
  have c := choices_ok h f g d
  refine ⟨finite _ _ _,?_,?_,?_,fun k => ⟨h.physical a k,h.diagnostics a k⟩⟩
  · rw [remote_at,Block.visits,Place.visit,Nat.mul_zero,steps]
    exact c.1
  · rw [choice,remote_at,Block.visits,Place.visit,Nat.mul_zero,steps]
    exact c.2.1
  rw [choice,remote_at,Block.visits,Place.visit,Nat.mul_one]
  exact c.2.2

end Rule30.ForwardBroadcast
