import Rule30.HiddenTileCascadeCode
import Rule30.HiddenTileAlarm

/-!
Place the three-input cascade thirty sites farther east. A lower
stripe will supply seven consecutive ones exactly at the result
time. Neither the data nor the pulse phase affects this timing.
-/
namespace Rule30.HiddenTile.Watch
open Ruler (frame)

def time (n : Nat) := Station.moment (n+1)
def edge (n : Nat) := Station.port (n+1)

theorem layout (n : Nat) :
    time n=Phase.transit n+32 ∧ edge n= -↑(time n) ∧
    Phase.port n=edge n+24 := by
  unfold time edge Phase.transit Phase.port Phase.lip Phase.start
  unfold Station.port Station.moment Station.transit
  omega

def board (n : Nat) (a b c : Bool) : Row := fun i =>
  if i<edge n then Station.rewind 0 (time n) (edge n-i-1).toNat else
    Cascade.seed n a b c (i-30)

variable {n t : Nat} {a b c : Bool}

theorem lower (n : Nat) (a b c : Bool) :
    Station.Calibrated (board n a b c) (n+1) := by
  intro i
  rw [board,if_pos (by unfold edge;omega)]
  rw [show (edge n-(Station.port (n+1)-↑i-1)-1).toNat=i by unfold edge;omega]
  rfl

theorem upper (n : Nat) (a b c : Bool) (t : Nat) (i : Int) (hi : edge n≤i) :
    frame (board n a b c) t i=frame (Cascade.seed n a b c) t (i-30) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin,board,if_neg (by omega)]
  | succ t ih =>
    rw [advance,advance,ih _ hi,ih _ (by omega),ih _ (by omega),
      show i+1-30=i-30+1 by omega,show i+2-30=i-30+2 by omega]

theorem idle (n : Nat) (a b c : Bool) (t : Nat) (i : Int)
    (hi : i+2*↑(t-(Phase.transit n+9))<Phase.port n) :
    frame (Cascade.seed n a b c) t i=braid (Cascade.labels b c) t (i-Phase.port n) := by
  induction t generalizing i with
  | zero => exact Cascade.stored n a b c (by omega) i (by omega)
  | succ t ih =>
    by_cases e : t+1≤Phase.transit n+9
    · exact Cascade.stored n a b c e i (by omega)
    have w := advance (braid (Cascade.labels b c) 0) t (i-Phase.port n)
    rw [HiddenTile.idle,HiddenTile.idle] at w
    rw [advance,ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega),
      show i+1-Phase.port n=i-Phase.port n+1 by omega,
      show i+2-Phase.port n=i-Phase.port n+2 by omega,w]

theorem shield (n : Nat) (a b c : Bool) : Station.Protected (board n a b c) (n+1) := by
  intro t ht
  change t<time n at ht
  have g := layout n
  change Gate.Cold _ (edge n) t
  rw [Gate.Cold,upper _ _ _ _ _ _ (by omega),upper _ _ _ _ _ _ (by omega),
    idle _ _ _ _ _ _ (by omega),idle _ _ _ _ _ _ (by omega),
    show edge n-30-Phase.port n= -54 by omega,show edge n+1-30-Phase.port n= -53 by omega]
  exact ⟨rfl,rfl⟩

def block (t : Nat) := (clock false t)*(1+2^26+2^52+2^78+2^104)
def extent (a : Bool) (u : Nat) := distance a-u-30

set_option maxHeartbeats 2000000 in
theorem firstBits : ∀ t : Fin 17, ∀ i : Fin 130,
    (block t.val).testBit i.val=lane false t.val (↑i.val) := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem firstTable : ∀ a, ∀ u : Fin (delay a),
    extent a u.val≤distance a+156-2*u.val ∧
    (seedRun a u.val)%2^(extent a u.val)=block (u.val%17)%2^(extent a u.val) := by
  decide +kernel

theorem init {x : Row} {d i : Int} (h : Loaded x d a) (ht : t<delay a)
    (hi : i+↑t<d-30) : frame x t i=lane false t (i-d) := by
  obtain ⟨f,w⟩ := h.strip t (by omega)
  have p : distance a%26=0 ∧ distance a≤130 := by cases a <;> decide
  have g : frame x t i=lane false t (i-(d-↑(distance a))) := by
    by_cases v : i<d-↑(distance a)
    · exact f _ v
    let k := (i-(d-↑(distance a))).toNat
    have hk : k<extent a t := by unfold k extent;omega
    obtain ⟨l,e⟩ := firstTable a ⟨t,ht⟩
    dsimp only at l e
    have z := w.trim l e k hk
    rw [show d-↑(distance a)+↑k=i by unfold k;omega,Nat.testBit_mod_two_pow,
      decide_eq_true hk,Bool.true_and,firstBits ⟨t%17,by omega⟩ ⟨k,by unfold k;omega⟩] at z
    dsimp only at z
    rw [z,lane,lane,clock_mod,show (↑k:Int)=i-(d-↑(distance a)) by unfold k;omega]
  rw [g,lane,lane,show (i-(d-↑(distance a)))%26=(i-d)%26 by omega]

theorem near (n : Nat) (a : Bool) (t : Nat) (ht : t≤time n) (i : Int) (hi : i+↑t< -30) :
    frame (Phase.source (Phase.start n) a) t i=lane false t (i-Phase.port n) := by
  have f := Phase.loaded (Phase.start n) a
  by_cases small : t<delay a
  · rw [init f small (by unfold Phase.start;omega),lane,lane,
      show (i-Phase.start n)%26=(i-Phase.port n)%26 by unfold Phase.port Phase.lip;omega]
  let k := (t-delay a)/68
  let u := (t-delay a)%68
  have e : t=delay a+(68*k+u) := by unfold k u;omega
  have l : u<68 := by unfold u;omega
  have p : delay a%17=0 ∧ distance a%26=0 ∧ distance a≤delay a+11 ∧ 68≤delay a :=
    by cases a <;> decide
  have z : k≤n+1 := by
    have g := (layout n).1
    unfold Phase.transit at g
    omega
  have g := Station.view (f.launched.travel k) l i (by
    unfold Phase.start Station.margin;split <;> omega)
  rw [←Ruler.add,←Ruler.add,←e,lane,clock,show u%17=t%17 by omega,
    show (i-(Phase.start n-↑(distance a)-78*↑k))%26=(i-Phase.port n)%26 by
      unfold Phase.port Phase.lip;omega] at g
  exact g

theorem view (n : Nat) (a b c : Bool) (t : Nat) (ht : t≤time n)
    (i : Int) (lo : edge n≤i-↑t) (hi : i<0) :
    run (board n a b c) t i=braid (Cascade.labels b c) t (i-↑t-30-Phase.port n) := by
  have w := upper n a b c t (i-↑t) lo
  rw [frame,Int.sub_add_cancel] at w
  rw [w]
  by_cases s : i-↑t-30<Phase.port n
  · exact idle _ _ _ _ _ _ (by have := layout n;omega)
  rw [Cascade.high _ _ _ _ _ _ (by omega),near _ _ _ ht _ (by omega),braid,
    Cascade.labels,if_neg (by omega),if_neg (by omega)]

end Rule30.HiddenTile.Watch
