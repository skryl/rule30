import Rule30.DoubleRelayBobbinTrackPostDovetailCollision

/-! Even at different moving scales, synchronized appointments on dyadic clocks already reveal their data on at least 35 earlier first-pin readings. Matching strict-past inverse histories cannot deliver an opposite pair. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Collision

def span (c : Clock) (i : Nat) := c.P*2^(3*i+2)

variable {c z : Clock} {i j k T : Nat}

theorem window (c : Clock) {p : CTS.Program} {w : Word} (h : Reader.Live p w) (i : Nat) :
    35*span c i≤Reader.tick c p w i := by
  have g := (Reader.interval c h i).1
  have a : span c i=Resume.group c i*4 := by
    rw [span,Resume.group,Nat.pow_add,←Nat.mul_assoc]
  rw [a];omega

theorem replay {m : Nat} (d : span c i ∣ m) (e : c.tap (3*i+1)=start T k)
    (l : m≤T) (u : 0<m) :
    (pins c.x T k ⟨T-m,by omega⟩).1=run c.x T (here k) := by
  have a : ∀r≥c.tap (3*i+1),Ruler.frame c.x m r=c.x r := by
    obtain ⟨n,rfl⟩ := d
    intro r s
    have b := c.periodic 0 (3*i+2) n r
      (Int.lt_of_lt_of_le (c.decrease (3*i+1)) s)
    rw [Nat.zero_add,c.zero,Clock.row,←Nat.mul_assoc] at b
    exact b
  have r := Ruler.same a (T-m) _ (Int.le_refl _)
  rw [←Ruler.add,Nat.add_sub_of_le l,e,Ruler.frame,Ruler.frame,start,Int.sub_add_cancel] at r
  exact r.symm

theorem powers (a : Nat) (e : c.P=2^a) (i : Nat) :
    span c i=2^(a+(3*i+2)) := by rw [span,e,←Nat.pow_add]

theorem dominates (a b : Nat) (e : c.P=2^a) (f : z.P=2^b) (i j : Nat) :
    span c i ∣ max (span c i) (span z j) := by
  rw [powers a e,powers b f]
  rcases Nat.le_total (a+(3*i+2)) (b+(3*j+2)) with g|g
  · rw [Nat.max_eq_right (Nat.pow_le_pow_right (by decide) g)]
    exact Nat.pow_dvd_pow 2 g
  rw [Nat.max_eq_left (Nat.pow_le_pow_right (by decide) g)]
  exact Nat.dvd_refl _

/-- At least 35 earlier first-pin readings, equally spaced, already
disagree on any two opposite dyadic Reader appointments sharing T,K. -/
theorem echoes {p q : CTS.Program} {w v : Word}
    (h : Reader.Live p w) (g : Reader.Live q v)
    (a b : Nat) (e : c.P=2^a) (f : z.P=2^b)
    (t : Reader.tick c p w i=T) (u : Reader.tick z q v j=T)
    (r : Reader.pin c p w i=here k) (s : Reader.pin z q v j=here k)
    (m : Nat) (l : 0<m) (o : m≤35) :
    let d := m*max (span c i) (span z j)
    ∃n : Fin T,n.val+d=T ∧
      (pins c.x T k n).1=heads p w i ∧ (pins z.x T k n).1=heads q v j := by
  intro d
  have v1 := window c h i
  have v2 := window z g j
  have y : d≤T := Nat.le_trans (Nat.mul_le_mul_right _ o) (by omega)
  have p1 : 0<span c i := Nat.mul_pos c.positive (Nat.two_pow_pos _)
  have w1 : 0<d := Nat.mul_pos l (by omega)
  have c1 : c.tap (3*i+1)=start T k := by rw [Reader.pin,t] at r;unfold start;omega
  have c2 : z.tap (3*j+1)=start T k := by rw [Reader.pin,u] at s;unfold start;omega
  have q1 : span c i ∣ d := Nat.dvd_mul_left_of_dvd (dominates a b e f i j) _
  have q2 : span z j ∣ d := by
    unfold d;rw [Nat.max_comm]
    exact Nat.dvd_mul_left_of_dvd (dominates b a f e j i) _
  refine ⟨⟨T-d,by omega⟩,by dsimp;omega,?_,?_⟩
  · rw [replay q1 c1 y w1,←t,←r]
    exact Reader.read c h i
  rw [replay q2 c2 y w1,←u,←s]
  exact Reader.read z g j

end Collision

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
