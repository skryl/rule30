import Rule30.HiddenTileGate

/-!
An installation with n+1 triples between the trigger and the hidden bit.
The two rays immediately below that bit have the idle effective interface
throughout the approach, even on the last tick before release.
-/
namespace Rule30.HiddenTile.Station
open Ruler (frame)

def transit (n : Nat) := 68*(n+1)
def moment (n : Nat) := transit n+32
def port (n : Nat) : Int := -↑(moment n)
def lip (n : Nat) := port n+28
def start (n : Nat) := lip n+78*↑(n+1)

def carrier (n : Nat) : Row := fun i =>
  if i<start n then lane false 0 (i-start n) else
  if i<start n+156 then trigger.testBit (i-start n).toNat else lane false 0 (i-start n)

theorem loaded (n : Nat) : Loaded (carrier n) (start n) false := by
  constructor
  · intro i hi
    rw [carrier,if_pos (by omega),lane,lane,show (i-(start n-26))%26=(i-start n)%26 by omega]
  intro k hk
  rw [carrier,head,Nat.testBit_two_pow_mul_add _ (show tile false<2^26 by decide)]
  by_cases a : k<26
  · rw [if_pos (by omega),if_pos a,lane,show ((start n-26+↑k-start n)%26).toNat=k by omega]
    rfl
  rw [if_neg (by omega),if_neg a,if_pos (by omega),show (start n-26+↑k-start n).toNat=k-26 by omega]

def labels (b : Bool) (i : Int) := b && decide (i= -1)

def above (n : Nat) (b : Bool) : Row := fun i =>
  if i<lip n then braid (labels b) 0 (i-lip n) else carrier n i

def Upper (x : Row) (n : Nat) (b : Bool) : Prop :=
  ∀ i≥port n, x i=above n b i

variable {x : Row} {n : Nat} {b : Bool}

theorem Upper.high (h : Upper x n b) (t : Nat) :
    ∀ i≥lip n, frame x t i=frame (carrier n) t i := by
  apply Ruler.same
  intro i hi
  rw [h i (by unfold lip at hi;omega),above,if_neg (by omega)]

theorem Upper.pair (h : Upper x n b) {t : Nat} (ht : t<transit n+9) :
    ∀ i, lip n≤i → i<lip n+2 → frame x t i=lane false t (i-lip n) := by
  intro i lo hi
  rw [h.high t i lo]
  by_cases v : t<transit n
  · have d := (loaded n).approach (t/68) (t:=t) (by omega) (by omega)
    rw [d i (by unfold start;unfold transit at v;omega),lane,lane]
    rw [show (i-start n)%26=(i-lip n)%26 by unfold start;omega]
  · let u := t-transit n
    have small : u<9 := by unfold u;omega
    have a := (loaded n).place n
    rw [show start n-78*↑(n+1)=lip n by unfold start;omega] at a
    have g := a.tip (t:=u) (by omega)
    rw [←Ruler.add,show 68*(n+1)+u=t by unfold u transit at *;omega,if_neg (by omega),
      if_neg (by omega)] at g
    have w : frame (carrier n) t i=(clock false u%2^2).testBit (i-lip n).toNat := by
      have w := g (i-lip n).toNat (by omega)
      rw [show lip n+↑(i-lip n).toNat=i by omega] at w
      exact w
    rw [w,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,lane,clock,clock,
      show u%17=t%17 by unfold u transit at *;omega,show ((i-lip n)%26).toNat=(i-lip n).toNat by omega]

theorem Upper.stored (h : Upper x n b) {t : Nat} (ht : t≤transit n+9) :
    ∀ i, port n≤i → i<lip n → frame x t i=braid (labels b) t (i-lip n) := by
  induction t with
  | zero =>
    intro i lo hi
    rw [Ruler.origin,h i lo,above,if_pos hi]
  | succ t ih =>
    have u (i : Int) (lo : port n≤i) (hi : i<lip n+2) :
        frame x t i=braid (labels b) t (i-lip n) := by
      by_cases g : i<lip n
      · exact ih (by omega) i lo g
      rw [h.pair (by omega) i (by omega) hi,braid,labels,decide_eq_false (by omega),Bool.and_false]
    intro i lo hi
    have w := advance (braid (labels b) 0) t (i-lip n)
    rw [idle,idle] at w
    rw [advance,u i lo (by omega),u (i+1) (by omega) (by omega),u (i+2) (by omega) (by omega),
      show i+1-lip n=i-lip n+1 by omega,show i+2-lip n=i-lip n+2 by omega,w]

theorem raw : ∀ b, ∀ i : Fin 28,
    braid (labels b) 9 (↑i.val-28)=(Gate.raw b).testBit i.val := by
  decide +kernel

theorem Upper.gate (h : Upper x n b) :
    Strip (frame x (transit n+9)) (port n) 32 (Gate.raw b) := by
  intro i hi
  by_cases l : i<28
  · rw [h.stored (by omega) _ (by omega) (by unfold lip;omega),
      show port n+↑i-lip n=↑i-28 by unfold lip;omega]
    have z := raw b ⟨i,l⟩
    simp only [braid,lane,clock,show (transit n+9)%17=9%17 by unfold transit;omega]
    exact z
  · have a := (loaded n).place n
    rw [show start n-78*↑(n+1)=lip n by unfold start;omega] at a
    have g := a.tip (t:=9) (by decide)
    rw [←Ruler.add] at g
    change Strip (frame (carrier n) (transit n+9)) (lip n) 4 12 at g
    rw [h.high _ _ (by unfold lip;omega),show port n+↑i=lip n+↑(i-28) by unfold lip;omega,
      g _ (by omega)]
    have z : ∀ e, ∀ k : Fin 4, (12:Nat).testBit k.val=(Gate.raw e).testBit (k.val+28) := by
      decide +kernel
    have y := z b ⟨i-28,by omega⟩
    dsimp only at y
    rw [show i-28+28=i by omega] at y
    exact y

theorem Upper.cold (h : Upper x n b) {t : Nat} (ht : t<moment n) :
    Gate.Cold (frame x t) (port n) t := by
  by_cases a : t<transit n+9
  · rw [Gate.Cold,h.stored (by omega) _ (by omega) (by unfold lip;omega),
      h.stored (by omega) _ (by omega) (by unfold lip;omega),
      show port n-lip n= -28 by unfold lip;omega,show port n+1-lip n= -27 by unfold lip;omega]
    cases b <;> exact ⟨rfl,rfl⟩
  let u := t-(transit n+9)
  have z := Gate.before h.gate u (by unfold u;unfold moment at ht;omega)
  rw [←Ruler.add,show transit n+9+u=t by unfold u;omega] at z
  unfold Gate.Cold lane clock at z ⊢
  rw [show (u+9)%17=t%17 by unfold u transit at *;omega] at z
  exact z

theorem Upper.report (h : Upper x n b) : run x (moment n) 0=b := by
  have a := Gate.release h.gate
  rw [←Ruler.add,show transit n+9+23=moment n by unfold moment;omega,
    frame,show port n+↑(moment n)=0 by unfold port;omega] at a
  exact a

end Rule30.HiddenTile.Station
