import Rule30.ForwardLanesGate

/-!
For a pair of stations every receiver visit coincides with a sender
visit. Both earlier writes then have an ordinary equation relating
them to the later writes. A single-site comparison at the earlier
write reaches the receiver unchanged on A. On B it reaches the
receiver exactly when the resident A allows it.
-/
namespace Rule30.ForwardLanes
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardBroadcast (Line)
open ForwardWall (Through flipSite)

structure Link (v : Frame) (s b : Block) (r : Nat) : Prop where
  send : Line v s
  recv : Line v b
  space : s.d+2≤b.d
  sync : b.period=s.period*r

variable {s b : Block} {v : Frame} {i j t k m n r : Nat} {x : Tape}

theorem index (c : Context) (i : Nat) :
    ∃ n, c.f+12803+i≤n ∧ n≤c.f+12803+i+1 ∧ c.place i=c.candidate n := by
  unfold Context.place
  dsimp only
  unfold ForwardBalance.choose
  split
  · exact ⟨_,Nat.le_refl _,by omega,rfl⟩
  exact ⟨_,by omega,Nat.le_refl _,rfl⟩

theorem distance {c : Context} (h : ForwardBalance.Ready c)
    (a : c.f+12803≤n) (e : n≤m) :
    (c.candidate n).d+m≤(c.candidate m).d+n := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases w : n=m+1
    · rw [w];exact Nat.le_refl _
    have f := h.candidate (show c.f+12803≤m by omega)
    have g := h.candidate (show c.f+12803≤m+1 by omega)
    have := f.grow g (by
      change 2^(m+1)=2^m+2^m
      rw [Nat.pow_succ,Nat.mul_two])
    have := ih (by omega)
    omega

theorem connect (v : Frame) (d : 2≤t) (e : i+t+1≤j) :
    let s := ForwardBroadcast.station v i
    let b := ForwardBroadcast.station v j
    s.d+t≤b.d ∧ ∃ r, Link v s b r := by
  let c := ForwardBroadcast.context v
  obtain ⟨n,f,g,u⟩ := index c i
  obtain ⟨m,p,q,w⟩ := index c j
  have h := distance (c:=c) (ForwardBroadcast.initial v)
    (show c.f+12803≤n by omega) (show n≤m by omega)
  have space : (c.place i).d+t≤(c.place j).d := by rw [u,w];omega
  refine ⟨space,2^(m-n),(ForwardBroadcast.locate v i).1,(ForwardBroadcast.locate v j).1,?_,?_⟩
  · change (c.place i).d+2≤(c.place j).d
    omega
  change (c.place j).period=(c.place i).period*2^(m-n)
  rw [u,w]
  change 2^m=2^n*2^(m-n)
  rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)]

theorem Link.clock (h : Link v s b r) (x : Tape) (k : Nat) :
    b.visits x k=s.visits x (r*k) := by
  change steps x (b.period*k)=steps x (s.period*(r*k))
  rw [h.sync,Nat.mul_assoc]

theorem Link.path (h : Link v s b r) (p : Bool) :
    wire b p (arrival s p)=site s p ∧ arrival s p≤prior b p := by
  have l : wire b p (arrival s p)=site s p := by
    rw [←(shape h.send p).1,wire,wire,h.send.front,h.recv.front]
  have f := (shape h.recv p).1
  have g := (shape h.recv p).2.2
  have := h.space
  have := gate_position s p
  have := gate_position b p
  refine ⟨l,?_⟩
  unfold wire at l f
  omega

def compareAt (x : Tape) (s b : Block) (p : Bool) :=
  steps (flipSite (steps x (arrival s p)) (site s p))
    (arrival b p-arrival s p) (site b p)

def Relay (x : Tape) (s b : Block) (p : Bool) :=
  let sent := word s p x
  let incoming := sent ^^ sign b p (arrival s p)
  word b p x=(old b p x ^^ (guard b p x || incoming)) ∧
  compareAt x s b p=(old b p x ^^ (guard b p x || !incoming)) ∧
  compareAt x s b p=(word b p x ^^ !guard b p x)

theorem Link.relay (h : Link v s b r) (a : Through x b.base b.d) (p : Bool) :
    Relay x s b p := by
  obtain ⟨u,w⟩ := h.path p
  have z := deliver h.recv a p w
  unfold Delivered comparison edited at z
  rw [u] at z
  exact z

theorem Link.accept (h : Link v s b r) (k : Nat) :
    let x := b.visits b.base k
    compareAt x s b (first b)=(!control b x) ∧
    compareAt x s b (!first b)=(record b x ^^ decide (k%2=0)) := by
  have a : Through (b.visits b.base k) b.base b.d :=
    h.recv.active.circuit.retain (fun _ _ => rfl) k
  have p := (h.relay a (first b)).2.2
  have q := (h.relay a (!first b)).2.2
  rw [clear_main h.recv a] at p
  rw [show guard b (!first b) (b.visits b.base k)=decide (k%2=1) from alternating h.recv k,
    show (!decide (k%2=1))=decide (k%2=0) by
      by_cases w : k%2=1
      · simp [w]
      simp [show k%2=0 by omega]] at q
  exact ⟨by simpa [control] using p,q⟩

/-- The launch phase samples a fixed subsequence of the sender.
Consequently the raw message at these particular instants repeats,
even though the same A bit alternates on nearby sender visits. -/
theorem Link.synchronized (h : Link v s b r) (k : Nat) (p : Bool) :
    word s p (s.visits s.base (r*k))=word s p s.base := by
  have a : Through (b.visits b.base k) b.base b.d :=
    h.recv.active.circuit.retain (fun _ _ => rfl) k
  have u : b.base=s.base := h.recv.base.trans h.send.base.symm
  rw [←h.clock,←u]
  have := h.space
  have := gate_position s p
  exact a.time _ _ (by omega)

end Rule30.ForwardLanes
