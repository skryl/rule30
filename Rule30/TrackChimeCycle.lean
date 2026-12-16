import Rule30.CompassQueueFastRaw

/-! A continuously changing stationary register can serve as a source
of fresh moving clock taps. No western blank tail is needed. -/
namespace Rule30.TrackChime.Cycle
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- At intervals R the western controller is unchanged. At consecutive
boundaries the first R cells may do anything except coincide. -/
structure Active (x : Row) (R : Nat) : Prop where
  positive : 0<R
  west : ∀i : Int,i<0 → run x R i=x i
  change : ∀n : Nat, ∃i : Int, 0≤i ∧ i<↑R ∧ run x (R*n) i≠run x (R*n+R) i

variable {x : Row} {R p : Nat} {d : Int}

theorem cannotReturn (g : Active x R) (l : 2*R≤p) :
    ¬∀i : Int,-↑p-2*↑R≤i → frame x p i=x i := by
  intro h
  let s := R-p%R
  let n := p/R+1
  have z : p+s=R*n := by
    have w := Nat.div_add_mod p R
    have a := Nat.mod_lt p g.positive
    unfold s n
    rw [Nat.mul_succ];omega
  have a : s≤R := Nat.sub_le ..
  obtain ⟨i,b,c,e⟩ := g.change n
  have f (u : Nat) (w : u≤2*R) :
      run x (p+u) i=run x u (i-↑p) := by
    have q := Ruler.same h u (i-↑p-↑u) (by omega)
    rw [←Ruler.add,frame,frame,show i-↑p-↑u+↑(p+u:Nat)=i by omega,
      Int.sub_add_cancel] at q
    exact q
  apply e
  rw [←z,show p+s+R=p+(R+s) by omega,f s (by omega),f (R+s) (by omega),run_add]
  symm
  exact light_cone (fun j _ hi => g.west _ (by omega))

def delta (x : Row) (d : Int) (p j : Nat) := frame x p (d-↑j) ^^ x (d-↑j)
def bound (d : Int) (p R : Nat) := (d+↑p+2*↑R).toNat
def search (x : Row) (d : Int) (p R : Nat) := Odometer.first (delta x d p) (bound d p R)

theorem witness (g : Active x R) (l : 2*R≤p) (h : ∀i≥d,frame x p i=x i) :
    frame x p (d-↑(search x d p R))≠x (d-↑(search x d p R)) := by
  intro v
  have q : delta x d p (search x d p R)=false := by rw [delta,v,Bool.xor_self]
  obtain ⟨_,f,u⟩ := Odometer.first_spec (delta x d p) (bound d p R)
  have a : search x d p R=bound d p R := u q
  apply cannotReturn g l
  intro i lo
  by_cases b : d≤i
  · exact h i b
  have w : delta x d p (d-i).toNat=false := by
    by_cases r : (d-i).toNat<search x d p R
    · exact f _ r
    rw [show (d-i).toNat=search x d p R by unfold bound at a;omega]
    exact q
  rw [delta,show d-↑(d-i).toNat=i by omega] at w
  exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ w

theorem returns (p : Nat) (h : ∀i≥d,frame x p i=x i) (n : Nat) :
    ∀i≥d,frame x (p*n) i=x i := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact fun _ _ => rfl
  | succ n ih =>
    intro i b
    rw [Nat.mul_succ,Ruler.add,Ruler.same ih _ _ b,h _ b]

def clock (x : Row) (R p E : Nat) (d : Int)
    (g : Active x R) (l : 2*R≤p) (h : ∀i≥d,frame x p i=x i) : Clock where
  x := x
  P := p
  E := E
  d := d
  H := h
  B j := search x d (p*2^j) R
  L j := witness g (Nat.le_trans l (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    (returns p h _)

theorem location (E j : Nat) (g : Active x R) (l : 2*R≤p) (h : ∀i≥d,frame x p i=x i) :
    -↑(p*2^j:Nat)-2*↑R≤(clock x R p E d g l h).tap j ∨ d< -↑(p*2^j:Nat)-2*↑R := by
  let c := clock x R p E d g l h
  have f : c.distance j≤search x d (p*2^j) R := (Odometer.first_spec (c.delta j) (c.B j)).1
  have e : search x d (p*2^j) R≤bound d (p*2^j) R := (Odometer.first_spec ..).1
  change _≤d-↑(c.distance j) ∨ _
  unfold bound at e
  omega

end Rule30.TrackChime.Cycle
