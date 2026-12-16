import Rule30.DoubleRelayBobbinTrackPostGlintMeetFlight
import Rule30.FlarePinMovie
import Rule30.ForwardLoomEchoGap

/-! Shorten the eastern flight by two cells. The two incoming
digits now meet two ticks before the output, giving a NOR while
keeping the same input-independent symbol at every earlier tick. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match
open Rule30.Double
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def cargo (T : Nat) (a b : Bool) := east (T-1) (!b) a
def goods (T : Nat) (a b : Bool) (t : Nat) := power t (cargo T a b)

variable {T p t : Nat}

/-- The physical collision produces equality, a second two-site
record, then NOR at the midpoint. -/
theorem exchange (a b : Bool) (l : 4≤T) (e : T%2=0) :
    (goods T a b (T-2)).testBit 2=(a == b) ∧
    (goods T a b (T-1)).testBit 0=true ∧
    (goods T a b (T-1)).testBit 1=(!a && b) ∧
    (goods T a b (T-1)).testBit 2=a ∧
    (goods T a b T).testBit 0= !(a || b) := by
  let low := car a 0 ^^^ ((if !b then 19 else 0 : Nat) <<< 2)
  have v : goods T a b (T-2)%2^6=low%2^6 := by
    unfold goods cargo
    rw [separate (!b) a (by omega),show 2*(T-1-(T-2))=2 by omega]
    have g : car a (T-2)=car a 0 := by unfold car;rw [show (T-2)%2=0 by omega]
    rw [g]
    have h := tip (!b) (t:=T-2) (by omega)
    rw [if_pos (show (T-2)%2=0 by omega)] at h
    unfold low
    rw [←h]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_xor]
    by_cases z : i<6
    · simp [z,show i-2<8 by omega]
    simp [z]
  have w : goods T a b (T-1)%2^4=H low%2^4 := by
    have y := H_low (show 4+2≤6 by decide) v
    rw [show goods T a b (T-1)=H (goods T a b (T-2)) by
      unfold goods;rw [show T-1=T-2+1 by omega,power_plus];rfl]
    exact y
  have z : goods T a b T%2^2=H (H low)%2^2 := by
    have y := H_low (show 2+2≤4 by decide) w
    rw [show goods T a b T=H (goods T a b (T-1)) by
      unfold goods;conv => lhs;arg 1;rw [show T=T-1+1 by omega]
      rw [power_plus];rfl]
    exact y
  have bit {x y k : Nat} (j : Nat) (m : x%2^k=y%2^k) (h : j<k) : x.testBit j=y.testBit j := by
    have u := congrArg (fun n : Nat => n.testBit j) m
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and] using u
  rw [bit 2 v (by decide),bit 0 w (by decide),bit 1 w (by decide),bit 2 w (by decide),
      bit 0 z (by decide)]
  unfold low
  cases a <;> cases b <;> decide

theorem shared (a b : Bool) (l : 4≤T) (e : T%2=0) (g : t<T) :
    let v := goods T a b t
    v.testBit 0=decide (t%2=1) ∧ (v.testBit 0 || v.testBit 1)=true := by
  by_cases h : t<T-1
  · exact symbol (!b) a h
  dsimp only
  rw [show t=T-1 by omega,(exchange a b l e).2.1,decide_eq_true (show (T-1)%2=1 by omega)]
  simp

def operand (T p : Nat) (a b : Bool) := seed (T-1) (p-1) (!b) a

/-- All inputs reuse the Pin installation for an inert reference.
Only sites p-T+2 and p+T-2 can differ from that reference. -/
def install (T p : Nat) (a b : Bool) : Row := fun j =>
  if j<↑p-↑T then Pin.install (operand T p false true) T p j else operand T p a b j

theorem right (a b : Bool) (j : Int) (l : ↑p-↑T+↑t≤j) :
    run (install T p a b) t j=run (operand T p a b) t j := by
  apply light_cone
  intro i g _
  rw [install,if_neg (by omega)]

theorem ray (a b : Bool) (l : 4≤T) (s : 1≤p) (t i : Nat) :
    run (install T p a b) t (↑p-↑T+↑t+↑i)=(goods T a b t).testBit i := by
  rw [right _ _ _ (by omega),operand,show (↑p-↑T+↑t+↑i:Int)=↑(p-1:Nat)-↑(T-1:Nat)+↑t+↑i by omega,main]
  rfl

theorem mid (a b : Bool) (l : 4≤T) (e : T%2=0) (s : 1≤p) :
    run (install T p a b) (T-2) p=(a == b) ∧
    run (install T p a b) (T-1) (↑p+1)=a ∧
    run (install T p a b) T p= !(a || b) := by
  obtain ⟨u,_,_,v,w⟩ := exchange a b l e
  rw [←ray a b l s] at u v w
  rw [show (↑p-↑T+↑(T-2:Nat)+↑(2:Nat):Int)=p by omega] at u
  rw [show (↑p-↑T+↑(T-1:Nat)+↑(2:Nat):Int)=↑p+1 by omega] at v
  rw [show (↑p-↑T+↑T+↑(0:Nat):Int)=p by omega] at w
  exact ⟨u,v,w⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match
