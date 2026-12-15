import Rule30.DoubleRelayBalanceLoad

/-!
An inverse odometer on the actual countdown. All digit taps are
computed once from the fixed origin, independently of both counters.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler Arithmetic

def bits (x : Row) : Tape := fun i => x (loc i) ^^ basis (loc i)
def mount (v : Tape) : Row := fun j => if j<0 then v (-1-j).toNat ^^ basis j else basis j
def retreat : Transform := fun v => bits (back (mount v) 512)
def radius (i : Nat) := 34+1536*2^i

theorem mounted (v : Tape) : Upper (mount v) := by
  intro j hj
  rw [mount,if_neg (by omega),upper _ hj]

theorem exact {x : Row} (h : Upper x) : mount (bits x)=x := by
  funext j
  rw [mount]
  split
  · rw [bits,show loc (-1-j).toNat=j by unfold loc;omega]
    simp
  rw [h _ (by omega),upper _ (by omega)]

private theorem cancel (a b c : Bool) : (a ^^ c ^^ (b ^^ c))=(a ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem lawful : Unitriangular retreat := by
  intro u v i h
  let x := back (mount u) 512
  let y := back (mount v) 512
  have e : frame x 512=mount u := (mounted u).blank.restore _
  have f : frame y 512=mount v := (mounted v).blank.restore _
  have g : ∀ j≥loc i+1, frame x 512 j=frame y 512 j := by
    rw [e,f]
    intro j hj
    unfold mount
    split
    · rw [h _ (by unfold loc at hj;omega)]
    rfl
  have z := reflect ((mounted u).blank.back _) ((mounted v).blank.back _) g
  have w := Routing.Op.edge x y 512 (loc i+↑(512:Nat)) (fun j hj => z _ (by omega))
  rw [Int.add_sub_cancel] at w
  change (frame x 512 (loc i) ^^ frame y 512 (loc i))=(x (loc i) ^^ y (loc i)) at w
  rw [e,f,mount,mount,if_pos (by unfold loc;omega),if_pos (by unfold loc;omega),
    show (-1-loc i).toNat=i by unfold loc;omega,cancel] at w
  unfold retreat bits
  rw [cancel]
  exact w.symm

theorem state (n : Nat) : iterate retreat n Odometer.blank=bits (load n) := by
  induction n with
  | zero =>
    funext i
    change false=(basis (loc i) ^^ basis (loc i))
    simp
  | succ n ih =>
    change retreat (iterate retreat n Odometer.blank)=_
    rw [ih,retreat,exact (loaded n),previousLoad]

def clock : Odometer.Clock where
  step := retreat
  lawful := lawful
  bound := radius
  live := by
    intro i
    have p : 0<2^i := Nat.two_pow_pos _
    rw [state,bits,show loc (radius i)=edge (2^i) by unfold radius loc edge;omega,
      (head _).one,front.west _ (by unfold edge;omega),decide_eq_false (by unfold edge;omega)]
    rfl

def atRay (i : Nat) := loc (clock.tap i)

theorem digits (y w : Nat) : clock.decode id (bits (load y)) w=y%2^w := by
  rw [←state]
  exact clock.read (delay:=id) (fun _ _ _ _ => rfl) _ _ y (fun _ _ => rfl)

theorem range (i : Nat) : i≤clock.tap i ∧ clock.tap i≤34+1536*2^i := by
  refine ⟨?_,clock.bounded i⟩
  induction i with
  | zero => omega
  | succ i ih => have := clock.grows i;omega

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
