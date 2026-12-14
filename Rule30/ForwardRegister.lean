import Rule30.ForwardRegisterGrowth

/-!
Linked registers on one ordinary Rule 30 orbit. The arity, number
of pairs, and addresses all grow without bound. The tests on the
lower markers are fixed functions of a recoded clock. The two
sweeps duplicate a computation, with the changed left record used
by the following port. They do not implement a tape head.
-/
namespace Rule30.ForwardRegister
open RingScan
open ForwardWall (Edge rays actual)
open Arithmetic (Agree)

def Operation (b : Board) (g : Nat) (y w v : Tape) :=
  w=b.write g y ∧ v=steps w g ∧ b.Stored v w ∧
  w b.u=(y b.u ^^ b.test b.n (b.low y)) ∧
  Agree b.n (b.low w) (b.advance (b.low y)) ∧
  b.high w=b.action g (b.low y) (b.high y) ∧
  ForwardQuarter.drive (steps y (b.tick g)) b.u=b.trigger g (b.tick g) (b.low y) ∧
  ∀ r, 4*r+4<b.W →
    let p := port w b.u r
    let z := output w b.u r
    port v b.u r=p ∧ output v b.u r=z ∧
    z.get p.side=(p.before.get p.side ^^ (lead w b.u r || p.aux)) ∧
    z.get (!p.side)=p.before.get (!p.side) ∧
    lead v b.u (r+1)=z.left ∧
    output v b.u (r+1)=(port v b.u (r+1)).after z.left

variable {x y : Tape} {b : Board} {f g k j n : Nat}

theorem Clock.operation (h : Clock b g) (e : b.Loaded g y k) :
    Operation b g y (b.write g y) (steps (b.write g y) g) :=
  ⟨rfl,rfl,h.keep (h.written e),h.first e,(h.step e).1,(h.step e).2,
    h.local_control e (fun _ _ => rfl) _,fun _ r => h.two_sweeps (h.written e) r⟩

theorem Clock.orbit (h : Clock b g) (e : b.Loaded g y k) (t : Nat) :
    Operation b g (rays (row y) (b.P*t)) (rays (row y) (b.P*t+(b.P-g)))
      (rays (row y) (b.P*(t+1))) := by
  rw [actual,actual,actual,Nat.mul_succ,steps_add,steps_add]
  have m := h.operation (e.repeat t)
  unfold Board.write at m
  rwa [←steps_add _ (b.P-g) g,Nat.sub_add_cancel (Nat.le_of_lt h.order.2)] at m

theorem growing (e : Edge x f) (j k : Nat) :
    let b := board x f j
    let a := first x f j
    let g := gap x f j
    let s := date b a k+g
    let t := date b a (k+1)
    s+2*b.n<t ∧ t+2*b.n<t+g ∧
    Transit.Lag.full b.n (b.test b.n) (b.flow 0)=true ∧ b.tick g<b.P-g ∧
    Transit.Lag.full b.n (b.trigger g (b.tick g)) (b.flow 0)=true ∧
    Operation b g (rays (row x) s) (rays (row x) t) (rays (row x) (t+g)) := by
  let b := board x f j
  let a := first x f j
  let g := gap x f j
  obtain ⟨u,d,h⟩ := available e j
  unfold spacing at u d
  have p (r : Nat) : rays (row x) (date b a r)=b.origin r := by
    rw [actual,date,Nat.add_comm,steps_add]
    rfl
  have l (r : Nat) : rays (row x) (date b a r+g)=b.load g r := by
    rw [actual,steps_add,←actual x (date b a r),p]
    rfl
  have m := h.operation (k:=k) (y:=b.load g k) (fun _ _ => rfl)
  rw [h.writing] at m
  refine ⟨?_,?_,h.valid.odd _,h.tick.1,h.tick.2,?_⟩
  · dsimp only [date]
    rw [Nat.mul_succ]
    omega
  · omega
  rw [l,p,l]
  exact m

theorem width (e : Edge x f) (n : Nat) :
    ∃ j, ∀ i≥j, n≤(board x f i).n ∧ 4*n<(board x f i).W ∧ n≤(board x f i).u := by
  obtain ⟨j,l⟩ := unbounded n
  refine ⟨j,?_⟩
  intro i r
  let b := board x f i
  have a : n≤b.n := l _ r
  have u : b.i+b.n+10≤b.u := (ForwardQuarter.scale e).unbounded _
  have t : b.W=4*b.n+2 := rfl
  change n≤b.n ∧ 4*n<b.W ∧ n≤b.u
  omega

theorem initialized (h : Clock b g) (v : Tape) (z : Bool) (p : Nat → Port) (r : 4*n<b.W) :
    let y := b.seed g v z p n
    let w := rays (row y) (b.P-g)
    (∀ j, b.u+b.W≤j → y j=false) ∧ Agree b.n (b.low y) v ∧ y b.u=z ∧
    w b.u=(z ^^ b.test b.n v) ∧ (∀ i<n, port w b.u i=p i) ∧
    ∀ k, Operation b g (rays (row y) (b.P*k)) (rays (row y) (b.P*k+(b.P-g)))
      (rays (row y) (b.P*(k+1))) := by
  obtain ⟨a,l,f,c,d⟩ := h.programmed v z p r
  simp only [actual _ (b.P-g)]
  exact ⟨b.blank _ _ _ _ _,l,f,c,d,h.orbit a⟩

end Rule30.ForwardRegister
