import Rule30.ForwardRoutesBank

/-!
All samples are on the unaided Rule 30 row. The route dates are
independent of all loaded cells. Two later phases suffice for
the corrections, always chosen by A.
-/
namespace Rule30.ForwardRoutes
open RingScan ForwardReach
open ForwardWall (Through Edge rays actual)

def Board.shot (b : Board) (x : Row) (k t : Nat) :=
  cells (rays x (b.period*k+t)) b.d

def Pulse (x : Row) (b : Board) (k : Nat) := b.shot x k b.route=ones

def Operation (x : Row) (b : Board) (k : Nat) :=
  let f := b.shot x k
  let g := b.shot x (k+1)
  let t := b.period*k+b.route
  let r := f b.route
  let v := f b.load
  let w := f (b.finish v.a)
  Law b f (g b.load) ∧
  rays x (t+1) (b.d+5)=(rays x t (b.d+5) ^^ (r.d || r.c)) ∧
  (f (b.readC v.a)).d=(!(v.c ^^ v.d) ^^ b.scheme.sign) ∧
  b.address w=(!b.address v) ∧
  g b.route=b.scheme.select w

variable {b : Board} {z : Tape}

theorem Board.shots (b : Board) (z : Tape) (k t : Nat) :
    b.shot (row z) k t=b.frame (b.visit z k) t := by
  rw [shot,actual,steps_add]
  rfl

theorem Board.output (b : Board) (z : Tape) (k : Nat) :
    let t := b.period*k+b.route
    let c := b.shot (row z) k b.route
    rays (row z) (t+1) (b.d+5)=(rays (row z) t (b.d+5) ^^ (c.d || c.c)) := by
  have out (w : Tape) (d : Nat) :
      push w (d+5) = (w (d+5) ^^ ((cells w d).d || (cells w d).c)) := rfl
  dsimp only [shot]
  rw [actual,actual,steps,out]

theorem Active.physical (h : Active b) (a : Through z b.base b.d) (k : Nat) :
    Operation (row z) b k := by
  have u : Through (b.visit z k) b.base b.d := h.circuit.retain a k
  have v : Through (steps (b.visit z k) b.period) b.base b.d := h.circuit.refresh u
  have r : b.visit z (k+1)=steps (b.visit z k) b.period := b.slot.advance z k
  have f := funext (b.shots z k)
  have g := funext (b.shots z (k+1))
  rw [r] at g
  have e := h.ended u
  have q := (h.early v).2.2
  rw [e.2] at q
  have j := b.output z k
  rw [f] at j
  unfold Operation
  rw [f,g]
  exact ⟨h.run u,j,h.parity u,(h.transfer u).1,q⟩

theorem Active.hit (h : Active b) (a : Through z b.base b.d) (k : Nat) :
    Pulse (row z) b k ↔ b.advance (b.input z) k=b.target := by
  have u : Through (b.visit z k) b.base b.d := h.circuit.retain a k
  rw [Pulse,Board.shots,(h.early u).2.2,Board.matching,h.future a]

theorem Active.alarm (h : Active b) (a : Through z b.base b.d)
    {q : Option Nat} (v : b.valid q) (e : b.input z=b.request q) (k : Nat) :
    Pulse (row z) b k ↔ q=some (k%b.loop) := by
  rw [h.hit a,e,b.programmed q v]

theorem Active.silent (h : Active b) (a : Through z b.base b.d)
    (e : (b.input z).a=(b.input z).b) (k : Nat) : ¬Pulse (row z) b k := by
  have g : (b.advance (b.input z) k).a=(b.advance (b.input z) k).b := by
    induction k with
    | zero => exact e
    | succ k ih => exact congrArg (!·) ih
  intro p
  rw [(h.hit a k).1 p] at g
  exact Bool.false_ne_true g

def farther (c : ForwardBalance.Context) (i : Nat) : Board :=
  ⟨ForwardSwitch.block c i⟩

theorem located {c : ForwardBalance.Context} (h : ForwardBalance.Ready c) (i : Nat) :
    Active (farther c i) ∧ c.f+12802+i≤(farther c i).d :=
  ForwardSwitch.located h i

/-- Both programs run on exactly the same four-cell prefix of the
payload and the five-cell bank retains its suffix permutation. -/
theorem machine (seed : Bool) (p : Program) (n : Nat) :
    let c := bank seed p n
    Edge c.x c.f ∧
    (∀ i, i<n →
      let b := board seed p i
      b.panel.view c.x b.load = p i b ∧
      ∀ k, Operation (row c.x) b k ∧ ForwardSwitch.Operation (row c.x) b.panel k ∧
      b.shot (row c.x) k b.load=b.advance (p i b).raw k ∧
      ∀ t, b.panel.memory c.x (k+1) t=b.panel.forward t (b.panel.memory c.x k t) ∧
        b.panel.backward t (b.panel.memory c.x (k+1) t)=b.panel.memory c.x k t) ∧
    (∀ i, c.f+12802+i≤(farther c i).d ∧ ∀ k, Operation (row c.x) (farther c i) k) := by
  have g := ForwardSwitch.valid seed (settings p) n
  refine ⟨g.edge,?_,?_⟩
  · intro i e
    let b := board seed p i
    obtain ⟨a,m,w⟩ := stored seed p e
    have h := built seed p i
    have u : ForwardSwitch.Active b.panel := h
    refine ⟨m,fun k => ⟨h.physical a k,u.physical a k,?_,u.memory a k⟩⟩
    rw [Board.shots,←w]
    exact h.future a k
  intro i
  obtain ⟨h,a⟩ := located g i
  exact ⟨a,fun k => h.physical (fun _ _ => rfl) k⟩

def alarms (q : Nat → Option Nat) (e : Nat → Bool) : Program :=
  fun i b => ⟨b.request (q i),e i⟩

/-- A finite list of independent silent or pulsing stations.
The first two possible phases are legal on every panel. -/
theorem programmed (seed : Bool) (q : Nat → Option Nat) (e : Nat → Bool)
    {i n : Nat} (j : i<n) (k : Nat) :
    let p := alarms q e
    let b := board seed p i
    let x := (bank seed p n).x
    b.valid (q i) → (Pulse (row x) b k ↔ q i=some (k%b.loop)) := by
  intro p b x v
  obtain ⟨a,_,l⟩ := stored seed p j
  exact (built seed p i).alarm a v l k

end Rule30.ForwardRoutes
