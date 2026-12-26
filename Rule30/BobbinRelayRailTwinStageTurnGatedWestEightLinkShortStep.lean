import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkShortCycle

/-!
The eight parallel lanes of the reduced period certificate are the
eight literal assignments. Every lane follows the actual orbit at
the 27 cells that can still affect the final contact.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Short
open Plan.Packed

set_option Elab.async false
set_option maxHeartbeats 6200000
set_option maxRecDepth 12000

def rolled (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => update 256 (rolled x t)

def lane (u v z : Bool) := u.toNat+2*v.toNat+4*z.toNat

def Track (ds : List Op) (n x j : Nat) :=
  ∀i : Nat,i<27 → bit 256 x i j=cell ds n (26-i)

theorem lanes : ∀u v z : Bool,lane u v z<8 := by decide
theorem values : ∀(u v z : Bool) (i : Fin 27),
    bit 256 bundle i.val (lane u v z)=literal u v z (26-i.val) := by decide +kernel

theorem phaseBits (k i j n : Nat) (b : j<256) (l : i<n) :
    bit 256 (tail k n) i j=stock (9*k+66-i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i<n
    · rw [tail,join_left b e,ih e]
    rw [tail,join_right (by omega),show i=n by omega,Nat.sub_self]
    cases h : stock (9*k+66-n) <;> simp [bit,b]

theorem moving {x : Row} {o : Int} {y j : Nat}
    (h : ∀i : Nat,i<43 → bit 256 y i j=x (o+↑i)) (t i : Nat) (l : i+2*t<43) :
    bit 256 (rolled y t) i j=Rule30.run x t (o+↑i+↑t) := by
  induction t generalizing i with
  | zero =>
    rw [rolled,Rule30.run,show o+↑i+↑(0:Nat)=o+↑i by omega]
    exact h _ (by omega)
  | succ t ih =>
    rw [rolled,update_bit,Rule30.run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show o+↑i+↑(t+1:Nat)-1=o+↑i+↑t by omega,
      show o+↑(i+1:Nat)+↑t=o+↑i+↑(t+1:Nat) by omega,
      show o+↑(i+2:Nat)+↑t=o+↑i+↑(t+1:Nat)+1 by omega]

theorem keep (x : Nat) {i j : Nat} (a : i<27) (b : j<256) :
    bit 256 (clip x) i j=bit 256 x i j := by
  change bit 256 (x &&& ones 6912) i j=_
  rw [bit,Nat.testBit_and,ones_bit,decide_eq_true (by omega),Bool.and_true]
  rfl

variable {ds : List Op} {n x j : Nat}

theorem step (h : Track ds (n+1) x j) (b : j<256) (l : 1≤n) :
    Track ds n (turn ((n+1)%67) x) j := by
  let q := (n+1)%67
  let y := launchWord (delay (n+1) ds) 0
  let o : Int := -9*(↑n:Int)-36
  have a : Ready y 0 (eight::delay n ds) := by
    rw [←next]
    exact ready _ _
  have g (i : Nat) (li : i<43) :
      bit 256 (join 256 27 x (tail q 16)) i j=y (o+↑i) := by
    rw [show y=launchWord (delay (n+1) ds) 0 by rfl,launchWord,load,
      if_pos (by unfold o;omega),
      show ((-1:Int)-(o+↑i)).toNat=9*(n+1)+26-i by unfold o;omega]
    change _=row (n+1) ds (9*(n+1)+26-i)
    by_cases t : i<27
    · rw [join_left b t,h i t,cell,show 9*(n+1)+(26-i)=9*(n+1)+26-i by omega]
    rw [join_right (by omega),regular _ _ _ (by omega)]
    have p := phaseBits q (i-27) j 16 b (by omega)
    rw [p,stock,stock]
    congr 1
    unfold q
    omega
  intro i li
  have r := moving g 8 i (by omega)
  rw [show o+↑i+↑(8:Nat)=0-1-1-↑(9*n+(26-i):Nat) by unfold o;omega,consume a] at r
  rw [turn,keep _ li b]
  exact r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Short
