import Rule30.DoubleRelayBobbinTrackPostGlintMeet

/-! Both operands use the same initial western cells. In the frame
moving right, the first bit and the OR of the first two bits stay
input-independent through the step preceding the collision. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
open Rule30.Double
set_option Elab.async false

def pull (y : Row) (q : Int) (s : Bool) : Nat → Bool × Bool
  | 0 => (s,true)
  | i+1 =>
    let z := pull y q s i
    (y (q-i) ^^ (z.1 || z.2),z.1)
def prior (y : Row) (q : Int) (s : Bool) : Row :=
  fun j => (pull y q s (q-j).toNat).1

/-- r ticks before the meeting at p. -/
def stock (T p : Nat) : Nat → Row
  | 0 => base
  | r+1 => prior (stock T p r) (↑p-↑(r+1:Nat)) (decide ((T-(r+1))%2=1))

def seed (T p : Nat) (a b : Bool) : Row := fun j =>
  if j<↑p-↑T then stock T p T j else (east T a b).testBit (j-(↑p-↑T)).toNat

private theorem previous {x y : Row} {q : Int} {s : Bool}
    (w : ∀j<q,x j=prior y q s j) (a : x q=s) (b : (x q || x (q+1))=true) :
    ∀j<q+1,Rule30.step x j=y j := by
  have l (k : Nat) : x (q-k)=(pull y q s k).1 := by
    cases k with
    | zero => simpa [pull] using a
    | succ k =>
      rw [w _ (by omega),prior,show (q-(q-↑(k+1:Nat))).toNat=k+1 by omega]
  intro j u
  let i := (q-j).toNat
  have e : q-i=j := by unfold i;omega
  have g : (x j || x (j+1))=((pull y q s i).1 || (pull y q s i).2) := by
    rw [←e,l]
    cases h : i with
    | zero => simpa [pull,a] using b
    | succ k => rw [show q-↑(k+1:Nat)+1=q-↑k by omega,l,pull]
  rw [Rule30.step,localRule,g,show j-1=q-↑(i+1:Nat) by omega,l,pull,e,Bool.xor_assoc,
      Bool.xor_self,Bool.xor_false]

variable {T p t : Nat} {a b : Bool}

theorem main (T p t : Nat) (a b : Bool) (i : Nat) :
    run (seed T p a b) t (↑p-↑T+↑t+↑i)=(power t (east T a b)).testBit i := by
  induction t generalizing i with
  | zero => rw [run,seed,if_neg (by omega),show (↑p-↑T+↑(0:Nat)+↑i-(↑p-↑T):Int).toNat=i by omega,power]
  | succ t ih =>
    rw [run,Rule30.step,show (↑p-↑T+↑(t+1:Nat)+↑i-1:Int)=↑p-↑T+↑t+↑i by omega,
        show (↑p-↑T+↑(t+1:Nat)+↑i:Int)=↑p-↑T+↑t+↑(i+1:Nat) by omega,
        show (↑p-↑T+↑t+↑(i+1:Nat)+1:Int)=↑p-↑T+↑t+↑(i+2:Nat) by omega,
        ih,ih,ih,power_plus]
    change localRule _ _ _=(H _).testBit i
    rw [H,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      Nat.add_comm 1 i,Nat.add_comm 2 i]
    rfl

theorem west (p : Nat) (a b : Bool) (l : t≤T) (j : Int) (h : j<↑p-↑T+↑t) :
    run (seed T p a b) t j=stock T p (T-t) j := by
  induction t generalizing j with
  | zero => rw [run,seed,if_pos (by omega),Nat.sub_zero]
  | succ t ih =>
    have z := symbol a b (show t<T by omega)
    dsimp only at z
    rw [←main T p t a b 0,←main T p t a b 1,Int.natCast_zero,Int.add_zero] at z
    rw [run]
    apply previous (q:=↑p-↑T+↑t) _ z.1 z.2 _ (by omega)
    intro i e
    rw [ih (by omega) _ e,show T-t=T-(t+1)+1 by omega,stock,
        show T-(T-(t+1)+1)=t by omega,
        show (↑p-↑(T-(t+1)+1:Nat):Int)=↑p-↑T+↑t by omega]

theorem meetWest (T p : Nat) (a b : Bool) (j : Int) (l : j<p) :
    run (seed T p a b) T j=base j := by
  rw [west p a b (Nat.le_refl T) j (by omega),Nat.sub_self,stock]

theorem meetEast (p : Nat) (a b : Bool) (l : 4≤T) (e : T%2=0)
    (i : Nat) (k : i<8) :
    run (seed T p a b) T (↑p+↑i)=(result a b).testBit i := by
  rw [show (↑p+↑i:Int)=↑p-↑T+↑T+↑i by omega,main,←collision a b l e,Nat.testBit_mod_two_pow,
      decide_eq_true k,Bool.true_and]

theorem live (p : Nat) (a b : Bool) (l : 4≤T) (e : T%2=0) :
    run (seed T p a b) T p=(a && b) := by
  have z := meetEast p a b l e 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  rw [z]
  cases a <;> cases b <;> decide

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
