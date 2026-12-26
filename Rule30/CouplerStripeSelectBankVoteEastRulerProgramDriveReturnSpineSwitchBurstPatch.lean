import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstLaunch

/-! Place a freely chosen ten-bit literal at the current
rank and a single anchor immediately west of it. The
coordinate is computed before looking at any of the ten
bits. A separation of 139 ranks guarantees the next gap. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


abbrev Literal := Fin 1024

def pos (r : Spine.Frame) (k : Nat) := r.pos 0 64 k

structure Ready (r : Spine.Frame) (k : Nat) : Prop where
  valid : Spine.Valid r 0 64
  gap : pos r k+128<r.left

def localBit (u : Literal) (i : Nat) :=
  if i=0 then true else u.val.testBit (i-1)

def piece (x : Row) (o : Int) (u : Literal) : Row :=
  fun i => if o<i then x i else
    if i<o-10 then false else localBit u (i-(o-10)).toNat

def put (r : Spine.Frame) (k : Nat) (u : Literal) : Spine.Frame :=
  ⟨piece r.row (pos r k) u,pos r k-10⟩

variable {x y : Row} {r s : Spine.Frame} {k d : Nat} {o : Int} {u : Literal}

theorem same (x : Row) (o : Int) (u : Literal) :
    Shared (o+1) (piece x o u) x := fun _ l => if_pos (by omega)

theorem anchor (x : Row) (o : Int) (u : Literal) :
    Flow.Edge (piece x o u) (o-10) := by
  constructor
  · rw [piece,if_neg (by omega),if_neg (by omega),Int.sub_self]
    rfl
  intro i l
  rw [piece,if_neg (by omega),if_pos l]

theorem painted (x : Row) (o : Int) (u : Literal) {i : Nat} (l : i<10) :
    piece x o u (o-9+↑i)=u.val.testBit i := by
  rw [piece,if_neg (by omega),if_neg (by omega),
    show (o-9+↑i-(o-10)).toNat=i+1 by omega]
  simp [localBit]

theorem distance (v : Spine.Valid r 0 64) (k d : Nat) :
    pos r (k+d)+↑d≤pos r k := by
  induction d with
  | zero => simp
  | succ d ih =>
    have z : pos r (k+d+1)<pos r (k+d) := v.order (Nat.lt_succ_self _)
    rw [←Nat.add_assoc]
    omega

theorem Ready.advance (h : Ready r k) (u : Literal) :
    Ready (put r k u) (k+139) ∧ ∀d,d≤k → pos (put r k u) d=pos r d := by
  have f := same r.row (pos r k) u
  have z : pos r k< -14-↑k := h.valid.deep k
  have v : Spine.Valid (put r k u) 0 64 :=
    ⟨fun i l => (f _ (by omega)).trans (h.valid.east _ l),anchor ..,
      Flow.inherits h.valid.high f (by omega),h.valid.field.stableClock (k:=k) f⟩
  have a : ∀d,d≤k → pos (put r k u) d=pos r d :=
    fun _ l => h.valid.field.prefix v.field f l
  refine ⟨⟨v,?_⟩,a⟩
  have g := distance v k 139
  rw [a k (Nat.le_refl _)] at g
  change _<pos r k-10
  omega

theorem Ready.guarded (h : Ready r k) (u : Literal) :
    guard (put r k u).row 0 (pos r k) 64 := by
  have g := h.gap
  intro i l e
  rw [Switch.Register.start]
  exact (same r.row (pos r k) u _ (by omega)).trans (h.valid.left.2 _ (by omega))

structure Installed (r : Spine.Frame) (k : Nat) (u : Literal) : Prop where
  active : Mounted r.row (pulse 64 k) (pos r k)
  input : ∀i : Nat,i<10 → r.row (pos r k-9+↑i)=u.val.testBit i

theorem Ready.install (h : Ready r k) (u : Literal) : Installed (put r k u) k u := by
  obtain ⟨a,e⟩ := h.advance u
  refine ⟨⟨a.valid.field.mark k,?_⟩,?_⟩ <;> rw [e _ (Nat.le_refl _)]
  · exact h.guarded u
  exact fun _ l => painted _ _ _ l

theorem Installed.keep (h : Installed r k u) (v : Spine.Valid s 0 64)
    (w : Shared (pos r k-9) s.row r.row) (e : pos s k=pos r k) : Installed s k u := by
  refine ⟨⟨v.field.mark k,?_⟩,?_⟩ <;> rw [e]
  · exact fun i l a => (w.after 0 i (by omega)).trans (h.active.clear i l a)
  exact fun i l => (w _ (by omega)).trans (h.input i l)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
