import Rule30.HiddenFollowPhaseTapOrbit

/-!
One stationary ten-site pattern in the repeated-true background.
The verification uses 24-tick pieces. Each piece checks its whole
observation interval by the ordinary cone bound and carries a
longer certified prefix into the next piece.
-/
namespace Rule30.HiddenFollow.Phase.Countdown
open HiddenTile
open Plan.Packed (join update)
open Packet (Has evolve)
open Ruler (frame)

def stock (p : Nat) := join 1 1194 (body true (p+26))
  (join 1 1194 (body true (p+13)) (body true p))
def active := join 1 3582 (stock 4) State.base.code

def mark (x : Row) (j : Int) := Strip x j 10 343
def hit (a z : Nat) := decide ((a >>> z)%2^10=343)

def blank : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | r+1,a,z => (!hit a z) && blank r (update 1 a) (z-1)

def chart (r : Nat) (last : Bool) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,n,a,z,_ => decide (r≤z ∧ z+10+r≤n) && blank r a z &&
      (!last || hit (evolve a r) (z-r))
  | t+1,n,a,z,c =>
    let w := c%4096
    let b := evolve a 24
    decide (24≤z ∧ z+34≤n) && blank 24 a z &&
      TagRelay.Sixteen.Ending.check w b 24 n a 0xffffffffffffffff (c >>> 12) &&
      chart r last t w b (z-24) (c >>> 1620)

def Quiet (x : Row) (j : Int) (t : Nat) := ∀ i<t, ¬mark (run x i) j

variable {x : Row} {j : Int} {n a z r t c : Nat} {last : Bool}

theorem compare (h : Has x j n a) (g : z+10≤n) :
    mark x (j+↑z) ↔ hit a z=true := by
  rw [hit,decide_eq_true_eq]
  have e (i : Nat) (l : i<10) :
      ((a >>> z)%2^10).testBit i=x (j+↑z+↑i) := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight,
      h _ (by omega),show j+↑(z+i:Nat)=j+↑z+↑i by omega]
  constructor
  · intro u
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases m : i<10
    · rw [e _ m,u _ m]
    rw [Nat.testBit_mod_two_pow,decide_eq_false m,Bool.false_and,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 343<2^10 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]
  intro u i l
  rw [←e i l,u]

theorem blank_ok (h : Has x j n a) (b : blank r a z=true) (g : r≤z) (p : z+10+r≤n) :
    Quiet x (j+↑z) r := by
  induction r generalizing x j n a z with
  | zero => intro i l;omega
  | succ r ih =>
    simp only [blank,Bool.and_eq_true,Bool.not_eq_true'] at b
    intro i l
    cases i with
    | zero =>
      rw [run,compare h (by omega)]
      simp [b.1]
    | succ i =>
      have u := ih (h.after (m:=n-2) 1 (by omega)) b.2 (by omega) (by omega)
      rw [Nat.add_comm,run_add,←show j+↑(1:Nat)+↑(z-1:Nat)=j+↑z by omega]
      exact u i (by omega)

theorem checked (h : Has x 0 n a) (b : chart r last t n a z c=true) :
    Quiet x z (24*t+r) ∧ (last=true → mark (run x (24*t+r)) z) := by
  induction t generalizing x n a z c with
  | zero =>
    rw [chart,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at b
    rw [Nat.mul_zero,Nat.zero_add]
    have g := blank_ok h b.1.2 b.1.1.1 b.1.1.2
    rw [Int.zero_add] at g
    refine ⟨g,fun l => ?_⟩
    have k := h.after (m:=n-2*r) r (by have := b.1.1;omega)
    have y := (compare k (z:=z-r) (by have := b.1.1;omega)).mpr (by simpa [l] using b.2)
    rwa [show (0:Int)+↑r+↑(z-r:Nat)=↑z by have := b.1.1;omega] at y
  | succ t ih =>
    rw [chart] at b
    simp only [Bool.and_eq_true,decide_eq_true_eq] at b
    obtain ⟨⟨⟨⟨l,u⟩,s⟩,m⟩,q⟩ := b
    have g := blank_ok h s l (by omega)
    rw [Int.zero_add] at g
    have k := (TagRelay.Sixteen.Ending.begin h).advance m
    obtain ⟨e,v⟩ := ih k.1 q
    have f (i : Nat) :
        mark (run (frame x 24) i) (z-24:Nat) ↔ mark (run x (24+i)) z := by
      have eq : frame x 24=Fir.view (run x 24) 24 := by
        funext r;rw [frame,Fir.view,show r+↑(24:Nat)=24+r by omega]
      rw [eq,Fir.view_run,run_add]
      unfold mark Strip
      simp only [Fir.view,show ∀i : Nat,(24:Int)+(↑(z-24:Nat)+↑i)=↑z+↑i by intros;omega]
    rw [show 24*(t+1)+r=24+(24*t+r) by omega]
    refine ⟨?_,fun y => (f _).mp (v y)⟩
    intro i li
    by_cases z1 : i<24
    · exact g _ z1
    have w := mt (f (i-24)).mpr (e (i-24) (by omega))
    rwa [Nat.add_sub_of_le (by omega)] at w

end Rule30.HiddenFollow.Phase.Countdown
