import Rule30.ForwardSwitchBank

/-!
Two sweeps through B and C on each visit. The first addressed result
chooses between D and E. The second addresses the surviving partner.
The just-written B is reloaded literally and selects another D or E
write on the next visit. That selection changes on every return.
-/
namespace Rule30.ForwardSwitch
open RingScan ForwardReach ForwardBalance
open ForwardWall (Through Edge rays actual)

def Block.shot (b : Block) (z : Row) (k t : Nat) :=
  frame (rays z (b.period*k+t)) b.d

def Operation (z : Row) (b : Block) (k : Nat) :=
  let f := b.shot z k
  let g := b.shot z (k+1)
  let c := b.period*k+b.route
  Both b.scheme (f b.start) (f b.first) (f b.route) (f b.reload) (f b.second) (f b.test) ∧
  rays z (c+1) (b.d+6)=(rays z c (b.d+6) ^^ ((f b.route).e || (f b.route).raw.d)) ∧
  (f b.finish).low=b.update (f b.start).low ∧ (g b.start).low=(f b.finish).low ∧
  (g b.start).raw.b=(f b.second).raw.b ∧
  (g b.source).raw.b=((f b.second).raw.b ^^ b.echo.sign) ∧
  (g b.source).raw.b=(!(f b.source).raw.b) ∧
  (g b.target).targets=(g b.source).targets.toggle ((f b.second).raw.b ^^ b.sign)

variable {b : Block} {x : Tape}

theorem Block.shots (b : Block) (x : Tape) (k t : Nat) :
    b.shot (row x) k t=b.view (b.visits x k) t := by
  rw [shot,actual,steps_add]
  rfl

theorem Active.physical (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    Operation (row x) b k := by
  have t := h.circuit.retain a k
  have u := h.circuit.retain a (k+1)
  have r : b.visits x (k+1)=steps (b.visits x k) b.period := b.slot.advance _ _
  have v : b.loaded (b.visits x (k+1))=(b.view (b.visits x k) b.finish).low := by
    rw [r]
    exact h.restored t
  have q : (b.view (b.visits x (k+1)) b.source).raw.b=(b.written x k ^^ b.echo.sign) := by
    have j := (h.signal u).1
    exact j.trans (congrArg (· ^^ b.echo.sign) (h.saved a k).2)
  have e : (b.view (b.visits x (k+1)) b.source).raw.b=
      (!(b.view (b.visits x k) b.source).raw.b) := by
    have z := (h.signal t).1
    rw [q,(h.saved a k).1,Bool.not_xor]
    exact congrArg (!·) z.symm
  unfold Operation
  simp only [Block.shots]
  refine ⟨h.run a k,?_,h.finish t,v,(h.saved a k).2,q,e,h.use_next a k⟩
  rw [actual,actual,steps,steps_add]
  rfl

theorem machine (seed : Bool) (p : Program) (n : Nat) :
    let c := compile seed p n
    Edge c.x c.f ∧
    (∀ i, i<n →
      let b := station seed p i
      (b.shot (row c.x) 0 b.first).targets=(p i b).targets ∧
      ∀ k, Operation (row c.x) b k ∧
        (b.shot (row c.x) k b.start).low=b.advance (p i b).initial k ∧
        b.control c.x (k+1)=(!b.control c.x k) ∧
        ∀ t, b.memory c.x (k+1) t=b.forward t (b.memory c.x k t) ∧
          b.backward t (b.memory c.x (k+1) t)=b.memory c.x k t) ∧
    (∀ i, c.f+12802+i≤(block c i).d ∧
      ∀ k, Operation (row c.x) (block c i) k) := by
  have v := valid seed p n
  refine ⟨v.edge,?_,?_⟩
  · intro i e
    let b := station seed p i
    have h := (built seed p i).1
    have a : Prepared b (compile seed p n).x (p i b) := bank seed p e
    dsimp only
    refine ⟨?_,fun k => ⟨h.physical a.low k,?_,h.switched a.low k,h.memory a.low k⟩⟩
    · rw [Block.shots,Block.visits,Place.visit,Nat.mul_zero,steps]
      exact a.other
    rw [Block.shots,←a.load]
    exact h.current a.low k
  intro i
  obtain ⟨h,a⟩ := located v i
  exact ⟨a,fun k => h.physical (fun _ _ => rfl) k⟩

def instructions (first second : Nat → Bool) (data : Nat → Pair) : Program :=
  fun i b => ⟨b.request (first i) (second i),data i⟩

/-- Any two successive first-sweep destinations per station. The
specified pair of choices recurs every four visits. -/
theorem programmed (seed : Bool) (first second : Nat → Bool) (data : Nat → Pair)
    (n i : Nat) (e : i<n) :
    let p := instructions first second data
    let x := (compile seed p n).x
    let b := station seed p i
    (b.shot (row x) 0 b.first).targets=data i ∧
    ∀ k, Operation (row x) b k ∧
      b.choice x (4*k)=first i ∧ b.choice x (4*k+1)=second i := by
  let p := instructions first second data
  have a := bank seed p e
  have h := (built seed p i).1
  exact ⟨((machine seed p n).2.1 i e).1,fun k =>
    ⟨h.physical a.low k,h.commands (u:=first i) (v:=second i) a.low a.load k⟩⟩

/-- One finite 38-cell seed has switches arbitrarily far away. At
each of them B is rewritten and governs a changing address forever. -/
theorem growing (y : Bool) (i k : Nat) :
    let c := ForwardBalance.origin y
    let b := block c i
    12839+i≤b.d ∧ Operation (row c.x) b k ∧ b.control c.x (k+1)=(!b.control c.x k) := by
  obtain ⟨h,a⟩ := located (initial y) i
  exact ⟨a,h.physical (fun _ _ => rfl) k,h.switched (fun _ _ => rfl) k⟩

end Rule30.ForwardSwitch
