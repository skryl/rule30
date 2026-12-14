import Rule30.MiniReuse
import Rule30.MiniCorridor

/-!
The two operations reuse one physical moving coordinate across
arbitrarily large gaps. The second result also enters the succeeding
first write. The repeated comparisons each require only their stated
edits. All clocked observations have an unedited special case.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right)

theorem returns {r : Row} {j b : Int} (h : ∀ i>b, r i=false)
    {n : Nat} (dep : b-j<n) (s t : Nat) :
    right r (2^n*s+t) j = right r t j := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,show 2^n*s+2^n+t=2^n*s+t+2^n by omega]
    have q := Cascade.prefix_period r b h n (2^n*s+t) (b-j) dep
    rw [Cascade.frame,Cascade.frame,show b+↑(2^n*s+t+2^n:Nat)-(b-j)=j+↑(2^n*s+t+2^n:Nat)
      by omega,show b+↑(2^n*s+t:Nat)-(b-j)=j+↑(2^n*s+t:Nat) by omega] at q
    exact q.trans ih

theorem quiet {r : Row} {b : Int} (h : ∀ i>b, r i=false) (t : Nat) :
    ∀ i>b, right r t i=false := by
  induction t with
  | zero => simpa [Ground.right,run]
  | succ t ih =>
    intro i hi
    rw [Ground.step,ih _ hi,ih _ (by omega),ih _ (by omega)]
    rfl

set_option exponentiation.threshold 26000
def interval (n : Nat) := 2^25738*n

theorem replay (x h d : Bool) (n t : Nat) (i : Int) (hi : -25736≤i) :
    right (loaded x h d) (interval n+t) i = right (loaded x h d) t i :=
  returns (b:=1) (fun _ _ => blank _ _ _ _ (by omega)) (n:=25738) (by omega) _ _

theorem repeat_gate (x h d : Bool) (n : Nat) :
    ProductGate (right (loaded x h d) (interval n)) x h d := by
  have s (i : Int) (hi : -25736≤i) :
      right (loaded x h d) (interval n) i = loaded x h d i := by
    simpa [Ground.right,run] using replay x h d n 0 i hi
  have e (t : Nat) (i : Int) (hi : -25736≤i) :
      right (right (loaded x h d) (interval n)) t i = right (loaded x h d) t i := by
    rw [← Ground.add,replay _ _ _ _ _ _ hi]
  have g := product x h d
  constructor
  · exact (s _ (by decide)).trans g.input
  · exact (s _ (by decide)).trans g.control
  · exact (s _ (by decide)).trans g.data
  · exact (e _ _ (by decide)).trans g.received
  · exact (e _ _ (by decide)).trans g.first_old
  · exact (e _ _ (by decide)).trans g.first_write
  · exact (e _ _ (by decide)).trans g.linked
  · exact (e _ _ (by decide)).trans g.second_old
  · exact (e _ _ (by decide)).trans g.second_write

/-- Supply any replacement f for the first write, then wait any
number of address periods before the late operation. -/
def delayed (x h d f : Bool) (n : Nat) :=
  right (Forward.put (right (loaded x h d) 25) (-25736) f) (interval n+17944)

theorem delayed_agrees (x h d f : Bool) (n : Nat) (i : Int) (hi : -25736≤i) :
    delayed x h d f n i = waitFor x h d f i := by
  apply returns (b:=1) (n:=25738) _ (by omega) n 17944
  intro j hj
  rw [Forward.put,if_neg (by omega)]
  exact quiet (b:=1) (fun _ _ => blank _ _ _ _ (by omega)) _ _ hj

theorem delayed_use (x h d f u b : Bool) (n : Nat) :
    let r := delayed x h d f n
    r (-25736)=(!f) ∧ r (-25685)=x ∧ r (-25721)=h ∧
    right (reprogram r u b) 36 (-25736) = (f ^^ ((!u) && b)) := by
  have c := controls x h d f
  dsimp only
  rw [delayed_agrees _ _ _ _ _ _ (by decide),wait_bit,
    delayed_agrees _ _ _ _ _ _ (by decide),c.1,delayed_agrees _ _ _ _ _ _ (by decide),c.2]
  refine ⟨rfl,rfl,rfl,Eq.trans (Spatial.cone ?_) (reuse x h d f u b)⟩
  intro l hl
  rw [reprogram,reprogram,Forward.put,Forward.put,Forward.put,Forward.put,
      delayed_agrees _ _ _ _ _ _ (by omega)]

theorem gaps (x h d : Bool) (n : Nat) :
    right (loaded x h d) 25 (-25736) = (d ^^ h) ∧
    right (loaded x h d) (interval n+18005) (-25736) =
      (right (loaded x h d) 25 (-25736) ^^ ((!x) && h)) := by
  rw [replay _ _ _ _ _ _ (by decide),(product x h d).second_write,early]
  cases x <;> cases h <;> cases d <;> decide

theorem beyond (n : Nat) : 18005 < interval (n+1)+25 := by
  have size : 18005 < 2^25738 := by decide +kernel
  unfold interval
  rw [Nat.mul_succ];omega

theorem back_again (x h d z : Bool) (n : Nat) :
    let r := Forward.put (right (loaded x h d) 18005) (-25736) z
    right r (interval (n+1)+25-18005) (-25736) = (z ^^ ((!x) && h)) := by
  dsimp only
  rw [difference,← Ground.add,show 18005+(interval (n+1)+25-18005)=interval (n+1)+25
    by have := beyond n;omega,replay _ _ _ _ _ _ (by decide),early,(product _ _ _).second_write]
  cases x <;> cases h <;> cases d <;> cases z <;> rfl

end Rule30.Diagonal.Packets.Mini.Contact
