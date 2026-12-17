import Rule30.TrackGraftSeed

/-! The local four-phase comparison lifts to every board using
only the finite region of dependence. -/
namespace Rule30.TrackGraft
open TrackBrake
set_option Elab.async false

def Window (x : Row) (z : Int) (H : Nat) (b : Bool) :=
  ∀j : Int,-2*H≤j → j<139 → x (z+j)=digit b.toNat j

def spot (x : Row) (z : Int) (t j : Nat) := run x t (z+↑j-t)
def flip (x : Row) (s : Int) : Row := fun i => if i=s then !x i else x i
def test (x : Row) (z : Int) (t p q : Nat) :=
  run (flip (run x t) (z+↑p-t)) 84 (z+↑q-↑(t+84:Nat))

variable {x : Row} {z : Int} {H k : Nat} {b : Bool}

theorem Window.raw (h : Window x z H b) (j : Int)
    (e : -2*H+2*↑(clock k)≤j) (g : j<139) :
    run x (clock k) (z+j-clock k)=digit (pattern b k) j := by
  change view x (clock k) (z+j)=_
  rw [cone (y:=digit b.toNat) (fun i a u => h i (by omega) (by omega)),runs b k j g]

theorem Window.bit (h : Window x z H b) (l : clock k≤H) (j : Nat) (g : j<139) :
    spot x z (clock k) j=(pattern b k).testBit j := by
  rw [spot,h.raw (k:=k) _ (by omega) (by omega),digit,if_pos (by omega),show (↑j:Int).toNat=j by omega]

theorem Window.bare (h : Window x z H false) (t j : Nat) (l : t≤H) (g : j<139) :
    spot x z t j=false := by
  have u : view (digit 0) t= digit 0 := by
    induction t with
    | zero => rw [start]
    | succ t ih =>
      funext q
      rw [tick,ih (by omega)]
      simp [digit,localRule]
  change view x t (z+↑j)=false
  rw [cone (y:=digit 0) (fun i a b => h i (by omega) (by omega)),u]
  simp [digit]

theorem Window.edited (h : Window x z H true) (l : clock (k+1)≤H) (p q : Nat) (g : q<139) :
    test x z (clock k) p q=(erase (pattern true k) p).testBit q := by
  let r := pattern true k ^^^ (1 <<< p)
  let w := flip (run x (clock k)) (z+↑p-clock k)
  have v : Holds (digit r) 139 r := fun _ _ => rfl
  have u : ∀i : Int,↑q-2*↑(84:Nat)≤i → i≤↑q → w (z-clock k+i)=digit r i := by
    intro i a b
    have m : clock k+84≤H := by unfold clock at *;omega
    rw [show z-↑(clock k)+i=z+i-↑(clock k) by omega]
    unfold w flip
    rw [h.raw (k:=k) i (by omega) (by omega)]
    unfold r
    by_cases t : 0≤i
    · simp only [digit,if_pos t,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,
        show p=i.toNat ↔ z+i-↑(clock k)=z+↑p-↑(clock k) by omega]
      split <;> simp_all
    rw [digit,digit,if_neg t,if_neg t,if_neg (by omega)]
  have a := cone (a:=z-clock k) (y:=digit r) (x:=w) (t:=84) (j:=↑q) u
  rw [(v.after 84).read q g,view,show z-↑(clock k)+↑q-↑(84:Nat)=
      z+↑q-↑(clock k+84:Nat) by omega] at a
  exact a

theorem Window.feed (h : Window x z H true) (l : clock (2*k+2)≤H) :
    let t := clock (2*k)
    let a := t+84
    let n := t+168
    spot x z t 0=true ∧ spot x z a 0=true ∧ spot x z a 3=true ∧
    spot x z n 0=true ∧ spot x z n 46=true ∧
    test x z t 0 0=false ∧ test x z t 0 3=false ∧
    test x z a 0 0=false ∧ test x z a 3 46=false ∧
    (0<k → spot x z t 46=true ∧ spot x z a 138=true ∧ test x z t 46 138=false) := by
  have e : clock (2*k+1)≤H := by unfold clock at *;omega
  have g : clock (2*k)≤H := by unfold clock at *;omega
  have f := panels true k
  have m := panels true (k+1)
  have r := responses k
  dsimp only
  rw [show clock (2*k)+84=clock (2*k+1) by unfold clock;omega,
      show clock (2*k)+168=clock (2*k+2) by unfold clock;omega,
      h.bit g 0 (by decide),h.bit e 0 (by decide),h.bit e 3 (by decide),
      h.bit l 0 (by decide),h.bit l 46 (by decide),
      h.edited e 0 0 (by decide),h.edited e 0 3 (by decide),
      h.edited l 0 0 (by decide),h.edited l 3 46 (by decide),
      h.bit g 46 (by decide),h.bit e 138 (by decide),h.edited e 46 138 (by decide)]
  rw [Nat.mul_succ] at m
  refine ⟨f.1,f.2.2.1,f.2.2.2.1,m.1,by simpa using m.2.1,r.1,r.2.1,r.2.2.1,r.2.2.2.1,?_⟩
  intro p
  exact ⟨by simpa [p] using f.2.1,by simpa [p] using f.2.2.2.2,r.2.2.2.2 p⟩

end Rule30.TrackGraft
