import Rule30.CompassTallyCarry

/-!
A written bit returns at the next command that addresses it. It
controls an XOR on another cell at that command. Arbitrary data
put in place of the write would reach the same XOR. No such edit
is used in the ordinary execution.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally.Board
open Pulse (Path)
open HeadContact (Train)
open Ruler (frame add)

variable (q : Board)

def laps (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => laps b n+q.span (b+n)

def wait (b j : Nat) := q.cost 0 b+q.laps (b+1) (2^j-1)
def rest (b j : Nat) := q.wait b j-q.delay j

theorem again (b n : Nat) : frame (q.row q.cap b) (q.laps b n)=q.row q.cap (b+n) := by
  induction n with
  | zero => exact Ruler.origin _
  | succ n ih =>
    have h := q.positive 0 (b+n)
    rw [cost,if_pos rfl] at h
    have e : q.span (b+n)=q.cap+q.cost 0 (b+n) := by rw [cost,if_pos rfl];omega
    rw [laps,add,ih,e,add,q.count (Nat.le_refl _) _ (Nat.le_refl _),Nat.sub_self,
      q.reset,Nat.add_assoc]

theorem nearest {a : Nat} (h : a≤q.cap) {b j : Nat} (v : 2^j ∣ b+1) :
    Path (q.row a (b+2^j)) (q.tap j) q.w (flag a) ∧
    ∀ k, 0<k → k<2^j → ¬Path (q.row a (b+k)) (q.tap j) q.w (flag a) := by
  constructor
  · rw [q.selected h,show b+2^j+1=b+1+2^j by omega]
    exact Nat.dvd_add v (Nat.dvd_refl _)
  intro k l u p
  have t := (q.selected h _ _).mp p
  rw [show b+k+1=b+1+k by omega] at t
  have := Nat.le_of_dvd l ((Nat.dvd_add_iff_right v).mpr t)
  omega

theorem later {a : Nat} (h : a≤q.cap) {b j : Nat} (v : 2^j ∣ b+1) :
    frame (q.hit a b j) (q.rest b j)=q.row q.cap (b+2^j) := by
  have m : q.delay j≤q.wait b j := by have := q.timely v;unfold wait;omega
  have := Nat.two_pow_pos j
  rw [hit,rest,←add,Nat.add_assoc,Nat.add_sub_of_le m,wait,add,
    q.count h _ (Nat.le_refl _),Nat.sub_self,add,q.reset,q.again,
    show b+1+(2^j-1)=b+2^j by omega]

theorem reused {a c : Nat} (h : a≤q.cap) (hc : c≤q.cap)
    {b j : Nat} (v : 2^j ∣ b+1) :
    q.row c (b+2^j) (q.tap j)=q.hit a b j (q.tap j) := by
  obtain ⟨m,e⟩ := v
  have f : b+2^j+1=2^j*(m+1) := by rw [Nat.mul_succ];omega
  rw [(q.carry hc f).2,(q.circuit h (show 2^j ∣ b+1 from ⟨_,e⟩)).2.2.2.1,(q.carry h e).2]
  by_cases u : m%2=1
  · simp [u,show (m+1)%2≠1 by omega]
  simp [u,show (m+1)%2=1 by omega]

private theorem xor {x : Row} {i : Int} (v : x (i+1)=false) :
    frame x 1 (i-1)=(x (i-1) ^^ x i) := by
  rw [Pulse.update,Ruler.origin,Int.sub_add_cancel,show i-1+2=i+1 by omega,v,Bool.or_false]

/-- The next addressed countdown. During every one of its
decrements the bit controls a neighboring XOR. -/
theorem action {a c : Nat} (h : a≤q.cap) (hc : c≤q.cap) (pos : 0<c)
    {b j : Nat} (v : 2^j ∣ b+1) :
    let x := q.row c (b+2^j)
    frame x 1 (q.tap j-1)=(x (q.tap j-1) ^^ q.hit a b j (q.tap j)) := by
  have f : 2^j ∣ b+2^j+1 := by
    rw [show b+2^j+1=b+1+2^j by omega]
    exact Nat.dvd_add v (Nat.dvd_refl _)
  obtain ⟨m,e⟩ := f
  have g := (q.carry hc e).1
  have u := q.below j
  have s := q.positions
  have w := g.gap (q.tap j+1) (by omega) (by unfold pulse;omega)
  rw [←q.reused h hc v]
  exact xor w

theorem handoff {a : Nat} (h : a≤q.cap) {b j : Nat} (v : 2^j ∣ b+1)
    (y : Row) (same : ∀ i>q.tap j, y i=q.hit a b j i) :
    let z := frame y (q.rest b j)
    z (q.tap j)=y (q.tap j) ∧
      (∀ i>q.tap j, z i=q.row q.cap (b+2^j) i) ∧
      frame z 1 (q.tap j-1)=(z (q.tap j-1) ^^ y (q.tap j)) := by
  have l := q.later h v
  have p : frame (q.hit a b j) (q.rest b j) (q.tap j)=q.hit a b j (q.tap j) :=
    by rw [l,q.reused h (Nat.le_refl _) v]
  obtain ⟨t,u⟩ := Path.reuse p same
  rw [l] at u
  refine ⟨t,u,?_⟩
  have f : 2^j ∣ b+2^j+1 := by
    rw [show b+2^j+1=b+1+2^j by omega]
    exact Nat.dvd_add v (Nat.dvd_refl _)
  obtain ⟨m,e⟩ := f
  have g := (q.carry (Nat.le_refl _) e).1
  have hi := q.positions
  have lo := q.below j
  have d := q.limit.1
  have w := (u (q.tap j+1) (by omega)).trans
    (g.gap _ (by omega) (by unfold pulse;omega))
  rw [xor w,t]

/-- No bound on the time, address or duration of a physical carry.
Either old-bit polarity occurs at arbitrarily deep addresses. -/
theorem unbounded {a : Nat} (h : a≤q.cap) (b bound : Nat) (v : Bool) :
    ∃ t n j, bound<t ∧ bound<j ∧ bound<q.delay j ∧
      frame (q.row a b) t=q.row 0 (b+n) ∧ 2^j ∣ b+n+1 ∧
      q.row 0 (b+n) (q.tap j)=v ∧ q.hit 0 (b+n) j (q.tap j)=(!v) := by
  let j := 2*(bound+q.L+1)
  let m := 2*(bound+b+1)+v.toNat
  have p : bound+b+1<m := by unfold m;omega
  have g : m≤2^j*m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  let n := 2^j*m-(b+1)
  have e : b+n+1=2^j*m := by unfold n;omega
  obtain ⟨t,u,f⟩ := q.visit h b n
  have r := (q.carry (Nat.zero_le _) e).2
  have w : decide (m%2=1)=v := by unfold m;cases v <;> simp <;> omega
  rw [w] at r
  have b0 : 2^j ∣ b+n+1 := ⟨m,e⟩
  refine ⟨t,n,j,by unfold n at u;omega,by unfold j;omega,?_,f,b0,r,?_⟩
  · have d := (q.times 0 j).2.1
    have s := (q.e.bounds (q.i+j)).1
    unfold Train.duration at d
    unfold j at *
    omega
  rw [(q.circuit (Nat.zero_le _) b0).2.2.2.1,r]

end Rule30.Rotor.Front.Pair.Compass.Tally.Board
