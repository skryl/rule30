import Rule30.WatchHeadShadowRead

/-! One infinite ordinary orbit reads each of infinitely many
addresses repeatedly. At a visit the high branch alters a neighboring
record, then uses the new value. Earlier taps and all sites above the
selected address recur. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

structure Spot (e : Receiver) (i : Nat) where
  u : Nat
  early : u<Receiver.spacing i
  active : Probe (frame e.seed u) (e.ray i)

def Uses (x : Row) (r : Int) (q b : Bool) : Prop :=
  let d := lag q b
  x r=q ∧ x (r+2)=b ∧ frame x 1 (r-1)=(x (r-1) ^^ q) ∧
  d≤2 ∧ (∀ t<d, frame x t r=true) ∧ frame x d r=false ∧
  frame x (d+1) (r-2)=(x (r-2) ^^ x (r-1)) ∧
  (q=true → ∀ v,frame (change x r v) d (r-2)=((!x (r-2)) ^^ v))

variable {x y : Row} {r : Int} {q b : Bool} {i : Nat} {e : Receiver}

theorem Probe.act (a : Probe x r) (f : x r=q) (g : x (r+2)=b) :
    Uses x r q b := by
  rw [←f,←g]
  obtain ⟨d,u,v,h⟩ := a.delay
  refine ⟨rfl,rfl,a.write,d,u,v,h,?_⟩
  intro k w
  rw [k]
  exact a.useChanged k w

theorem Probe.near (a : Probe x r) (h : ∀ k,r<k → k≤r+3 → y k=x k) : Probe y r := by
  unfold Probe
  rw [h _ (by omega) (by omega),h _ (by omega) (by omega),HeadGauge.tick,
    show r+1+1=r+2 by omega,show r+1+2=r+3 by omega,h _ (by omega) (by omega),
    h _ (by omega) (by omega),h _ (by omega) (by omega)]
  rw [Probe,HeadGauge.tick,show r+1+1=r+2 by omega,show r+1+2=r+3 by omega] at a
  exact a

namespace Spot

variable (s : Spot e i)

def date (m : Nat) := Receiver.spacing i*m+s.u
def level (m : Nat) := 2^i*m+s.u/15
def phase := s.u%15
def bit (m : Nat) := frame e.seed s.u (e.ray i) ^^ decide (m%2=1)
def kind := frame e.seed s.u (e.ray i+2)

theorem clock (m : Nat) : 15*s.level m+s.phase=s.date m := by
  unfold level phase date Receiver.spacing
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

theorem digit (m : Nat) : s.level m/2^i=m := by
  have p : 0<2^i := Nat.two_pow_pos _
  have h := s.early
  unfold Receiver.spacing at h
  rw [level,Nat.add_comm,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (by omega),Nat.zero_add]

theorem high (m : Nat) (k : Int) (l : e.ray i<k) :
    frame e.seed (s.date m) k=frame e.seed s.u k := e.intact i m s.u k l

theorem receive (m : Nat) (h : ∀ k,e.ray i≤k → k≤e.ray i+3 →
    x k=frame e.seed (s.date m) k) :
    Uses x (e.ray i) (s.bit m) s.kind := by
  have c : ∀ k,e.ray i<k → k≤e.ray i+3 → x k=frame e.seed s.u k :=
    fun k l g => (h k (by omega) g).trans (s.high m k l)
  apply (s.active.near c).act
  · rw [h _ (by omega) (by omega)]
    exact e.value i m s.u
  exact c _ (by omega) (by omega)

theorem forever (m : Nat) :
    Uses (frame e.seed (s.date m)) (e.ray i) (s.bit m) s.kind :=
  s.receive m (fun _ _ _ => rfl)

theorem alternating (m : Nat) : s.bit (m+1)=(!s.bit m) := by
  by_cases a : m%2=1
  · simp [bit,a,show (m+1)%2=0 by omega]
  simp [bit,a,show (m+1)%2=1 by omega]

end Spot

theorem recurring (e : Receiver) (i : Nat) (l : 0<i) : Nonempty (Spot e i) := by
  obtain ⟨u,a,b⟩ := e.exposedAt i l
  exact ⟨⟨u,a,b⟩⟩

end Rule30.HeadShadow
