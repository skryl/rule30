import Rule30.CompassTallyHandoff

/-!
Read A by the first high cell strictly above the parity ray.
Once A is known, one sample per bit of B suffices at any command.
The calibration uses forward runs from the train seed. Adding a
power of two to B changes exactly the corresponding first ray and
no higher ray, even between commands.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally.Board
open Arithmetic (Tape Transform Unitriangular)
open HeadContact (Train)
open Ruler (frame)
open Odometer (Clock first_spec)

variable (q : Board)

def readA (x : Row) :=
  Odometer.first (fun i => x (q.r+↑i+1)) (2*q.cap+1) / 2

theorem measured {a : Nat} (h : a≤q.cap) (b : Nat) : q.readA (q.row a b)=a := by
  have p := q.marker h b
  have u := q.positions
  let k := (q.pulse a-q.r-1).toNat
  have l : k≤2*q.cap+1 ∧ k/2=a ∧ q.r+↑k+1=q.pulse a := by
    unfold k pulse
    omega
  have hi : q.row a b (q.r+↑k+1)=true := by rw [l.2.2,p.first]
  have lo : ∀ j<k, q.row a b (q.r+↑j+1)=false :=
    fun _ v => p.gap _ (by omega) (by omega)
  rw [readA,found l.1 hi lo,l.2.1]

def dial (a : Nat) : Transform := fun v =>
  q.e.memory (frame (q.e.attach v) (q.age a))

theorem lawful (a : Nat) : Unitriangular (q.dial a) := by
  intro u v i g
  let j := q.e.site-1-↑i
  have right : ∀ k>j, q.e.attach u k=q.e.attach v k := by
    intro k hk
    simp only [Train.attach]
    split
    · exact g _ (by unfold j at hk;omega)
    rfl
  change (frame (q.e.attach u) (q.age a) j ^^ frame (q.e.attach v) (q.age a) j)=(u i ^^ v i)
  by_cases f : u i=v i
  · have h : ∀ k≥j, q.e.attach u k=q.e.attach v k := by
      intro k hk
      by_cases z : j=k
      · rw [←z];unfold j;rw [q.e.here,q.e.here,f]
      exact right _ (by omega)
    simp [Ruler.same h (q.age a) j (Int.le_refl _),f]
  have diff : Rightmost (q.e.attach u) (q.e.attach v) j :=
    ⟨by unfold j;rw [q.e.here,q.e.here];exact f,right⟩
  exact (show ∀ b c d e : Bool, b≠c → d≠e → (d ^^ e)=(b ^^ c) by decide)
    _ _ _ _ f (Ruler.front diff (q.age a)).1

def view (a : Nat) (x : Row) : Row := fun j =>
  if q.r<j then frame q.e.seed (q.age a) j else x j

def readB (a : Nat) (x : Row) (width : Nat) :=
  invert width (q.e.clock.decode (q.dial a) (q.e.memory (q.view a x)) (q.i+width)/2^q.i)

theorem recovered (a b n : Nat) (x : Row) (ok : ∀ j<n, x (q.tap j)=q.row a b (q.tap j)) :
    q.readB a x n=b%2^n := by
  have d : q.e.clock.decode (q.dial a) (q.e.memory (q.view a x)) (q.i+n)=
      (2^q.i*rank b)%2^(q.i+n) := by
    apply q.e.clock.read (q.lawful a)
    intro j hj
    rw [Clock.sample,dial,q.e.state,q.e.restore,Train.memory,Train.memory,
      show q.e.site-1-↑(q.e.clock.tap j)=q.e.ray j by unfold Train.ray Train.distance;omega,
      view]
    by_cases low : j<q.i
    · have right : q.r<q.e.ray j := by
        have u := q.e.increasing low
        unfold r Train.ray
        omega
      rw [if_pos right,←q.top a b _ right]
      rfl
    obtain ⟨k,rfl⟩ : ∃ k, j=q.i+k := ⟨j-q.i,by omega⟩
    rw [show q.e.ray (q.i+k)=q.tap k from rfl,if_neg (Int.not_lt.mpr (q.below k))]
    exact ok k (by omega)
  rw [readB,d,Nat.pow_add,Nat.mod_mul_right_div_self,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    inverted]

theorem decoded {a : Nat} (h : a≤q.cap) (b n : Nat) :
    let x := q.row a b
    q.readA x=a ∧ q.readB (q.readA x) x n=b%2^n := by
  dsimp only
  rw [q.measured h,q.recovered a b n _ (fun _ _ => rfl)]
  exact ⟨rfl,rfl⟩

theorem update {a : Nat} (h : a≤q.cap) (b t n : Nat) :
    let x := frame (q.row a b) (q.elapsed a b t)
    let s := iterateSource q.next (a,b) t
    let y := frame x (q.cost s.1 s.2)
    q.readA x=s.1 ∧ q.readB (q.readA x) x n=s.2%2^n ∧
      q.readA y=q.nextA s.1 ∧
      q.readB (q.readA y) y n=(s.2+(x q.w).toNat)%2^n := by
  obtain ⟨_,h',e⟩ := q.simulation h b t
  dsimp only
  rw [e,q.step h',(q.gate h' _).first,←(bump _ _).1]
  exact ⟨(q.decoded h' _ n).1,(q.decoded h' _ n).2,q.decoded (q.bound h') _ n⟩

theorem separate (a b j t : Nat) :
    Rightmost (frame (q.row a (b+2^j)) t) (frame (q.row a b) t) (q.tap j) := by
  apply Ruler.front
  apply Ruler.front
  have h : rank (b+2^j)=rank b+2^j*(2*(2*(b+1)+2^j)+1) := by
    rw [rank,rank,show b+2^j+1=b+1+2^j by omega,difference]
  rw [epoch,epoch,h,Nat.mul_add,←Nat.mul_assoc (2^q.i) (2^j),←Nat.pow_add,
    Nat.add_comm,Train.phase_add]
  have f : q.e.seed (q.tap j)=false := by
    have := (q.e.bounds (q.i+j)).1
    exact q.e.start.2 _ (by unfold tap Train.ray;omega)
  rw [show q.e.phase (2^q.i*rank b)=frame q.e.seed (q.e.period*(2^q.i*rank b)) from rfl]
  apply Ruler.front
  constructor
  · rw [f,tap,q.e.value]
    simp [show (2*(2*(b+1)+2^j)+1)%2=1 by omega]
  exact q.e.armed _ _

end Rule30.Rotor.Front.Pair.Compass.Tally.Board
