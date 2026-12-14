import Rule30.CompassPulsePath

/-!
Carry propagation starts at the two physical outputs of the word
test. At a reached tap these cells control a real write, however
far away that tap is. All statements refer to the same orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse.Job
open Ruler (frame)
open HeadContact (single Train)

variable (q : Job)

def Present (j : Nat) : Prop := j<q.width ∨ zero q.a=true

theorem available (b n j : Nat) (h : q.Present j) (k : Int)
    (l : q.tap j≤k) (u : k≤q.r) : q.gate b n k=q.read (q.value b n) k := by
  rcases h with lo|z
  · have f := (q.tap_range j lo).1
    rw [q.repeat_gate _ _ _ (by omega),q.bank _ _ (by omega) u]
  rw [gate,q.enabled b n z,q.sample,value,if_pos z]

theorem clear (b n j m : Nat) (h : q.Present j) (v : q.value b n+1=2^j*m) :
    Path (q.gate b n) (q.tap j) q.w (zero q.a) ∧
      q.gate b n (q.tap j)=decide (m%2=1) := by
  have e : q.old (q.value b n)=single.phase (2^(q.i+j)*m) := by
    rw [old,time,v,P,Nat.pow_add,Nat.mul_assoc]
  have low : q.tap j≤q.r := q.tap_le j
  have a := q.span
  have g : ∀ k, q.tap j<k → k<0 → q.old (q.value b n) k=false := by
    intro k l u
    rw [e]
    exact single.clear (q.i+j) m _ l u
  have s := q.command b n
  refine ⟨⟨by omega,s.flag,s.twin,?_⟩,?_⟩
  · intro k l u
    by_cases side : q.r<k
    · exact s.dark _ side u
    rw [q.available b n j h k (by omega) (by omega),read]
    unfold w at a
    have t : ∀ i, k<i → i≤k+2*↑q.L → q.old (q.value b n) i=false :=
      fun i li ui => g i (by omega) (by omega)
    rw [hold t,g _ l (by omega)]
  rw [q.available b n j h _ (Int.le_refl _) low,read]
  unfold w at a
  have t : ∀ i, q.tap j<i → i≤q.tap j+2*↑q.L → q.old (q.value b n) i=false :=
    fun i li ui => g i li (by omega)
  rw [hold t,e,tap,single.value]

theorem selected (b n j : Nat) (h : q.Present j) :
    Path (q.gate b n) (q.tap j) q.w (zero q.a) ↔ 2^j ∣ q.value b n+1 := by
  constructor
  · intro p
    obtain ⟨i,m,v⟩ := Ruler.decompose (q.value b n+1) (by omega)
    by_cases lo : j≤i
    · rw [v]
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 lo) (Nat.dvd_mul_right _ _)
    have small : q.Present i := h.imp_left (fun l => by omega)
    have a := (q.clear b n i (2*m+1) small v).2
    have l := p.gap _ (q.tap_strict (show i<j by omega))
      (Int.lt_of_le_of_lt (q.tap_le i) q.ordering.2.1)
    rw [l,decide_eq_true (show (2*m+1)%2=1 by omega)] at a
    contradiction
  rintro ⟨m,v⟩
  exact (q.clear b n j m h v).1

def crossing (j : Nat) := travel (q.tap j) q.w
def hit (b n j : Nat) := frame (q.gate b n) (q.crossing j)
def stride (j : Nat) := if zero q.a then 2^j else 1

theorem immediate : q.crossing 0=q.delay := by
  have := q.span
  rw [crossing,q.tap_zero,delay,travel,flight]
  omega

theorem visit (b n j m : Nat) (h : q.Present j) (v : q.value b n+1=2^j*m) :
    let x := q.gate b n
    let y := q.gate b (n+q.stride j)
    let r := q.tap j
    x r=decide (m%2=1) ∧ q.hit b n j r=(x r ^^ x q.w) ∧
    y r=q.hit b n j r ∧
    frame (Socket.replace x q.w (!x q.w)) (q.crossing j) r=(!q.hit b n j r) := by
  obtain ⟨p,t⟩ := q.clear b n j m h v
  refine ⟨t,?_,?_,?_⟩
  · dsimp only
    rw [p.first]
    exact p.send
  · dsimp only
    rw [hit,crossing,p.send,t]
    cases z : zero q.a with
    | false =>
      have l : q.value b (n+q.stride j)+1=2^j*m := by
        rw [value,if_neg (by simp [z])] at v ⊢
        exact v
      exact (q.clear _ _ j m h l).2.trans (by simp)
    | true =>
      have l : q.value b (n+q.stride j)+1=2^j*(m+1) := by
        rw [value,if_pos z,stride,if_pos z,Nat.mul_succ]
        rw [value,if_pos z] at v
        omega
      rw [(q.clear _ _ j (m+1) h l).2]
      by_cases u : m%2=1
      · simp [u,show (m+1)%2≠1 by omega]
      simp [u,show (m+1)%2=1 by omega]
  dsimp only
  rw [p.first]
  exact p.diagnostic

end Rule30.Rotor.Front.Pair.Compass.Pulse.Job
