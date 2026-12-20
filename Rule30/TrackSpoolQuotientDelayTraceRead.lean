import Rule30.TrackSpoolQuotientDelayTraceTime

/-!
Apply the independent two-command readout to a weighted tag sweep.
Only the source, initial phase and word length are observer parameters.
The suffix may have arbitrary length, arbitrary holes and all-zero writes.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Compact.Trace
open Order (Word)
open HiddenTile HiddenFollow.Phase
open Arithmetic (Unitriangular Transform)
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def start (p : CTS.Program) (i : Fin p.size) (n : Nat) :=
  age (data p i false false (List.replicate n false))
def sample (p : CTS.Program) (i : Fin p.size) (a b : Bool) (w : Word) :=
  frame (board p i a b w) (time p i a b w)
def size (p : CTS.Program) (i : Fin p.size) (n : Nat) :=
  4+Order.capacity p (after p i) n
def suffix (p : CTS.Program) (i : Fin p.size) (n : Nat) (x : Row) :=
  Order.decode p (after p i) n ((recover (start p i n) (size p i n) x)/16)

variable {p : CTS.Program} (i : Fin p.size) (a b : Bool) (w : Word)

theorem head : Strip (sample p i a b w) (-12) 12 (cells a b) := by
  have e := Digits.read (d:=count p i a b w) (A:=age (data p i a b w))
    (arrives p i a b w) (z:=fun _ => false) (left _ _ _)
  change Strip (sample p i a b w) _ _ _ at e
  conv at e => arg 4;rw [count,table]
  exact e

theorem fixed : age (data p i a b w)=start p i w.length := by
  unfold start
  apply (Order.common _).1
  rw [(independent _ _ _ _ _).1,(independent _ _ _ _ _).1,List.length_replicate]

theorem space : count p i a b w<2^size p i w.length ∧
    count p i a b w / 16=Order.pending p (after p i) w := by
  have h := Order.sufficient (after p i) w
  have l : front a b<16 := by cases a <;> cases b <;> decide
  rw [size,Nat.pow_add,count]
  omega

theorem stored (e f : Bool) :
    let x := execute (sample p i a b w) e f
    observe x=⟨a,b,e,f⟩ ∧ x (-8)=(!f) ∧ suffix p i w.length x=Tag.writes p (after p i) w := by
  have h := head i a b w
  have r := arrives p i a b w
  have g := Time.at_pulse (d:=count p i a b w) (A:=age (data p i a b w))
    r (left _ _ _)
  obtain ⟨u,v⟩ := test h e f
  refine ⟨u,v,?_⟩
  dsimp only
  rw [suffix,←fixed i a b w,retained h r.2.1 g,
    Nat.mod_eq_of_lt (space i a b w).1,(space i a b w).2,Order.read]

theorem limited {x y : Row} (h : ∀j : Nat,j<5 → x (-12+↑j)=y (-12+↑j))
    {A n : Nat} (s : ∀k<n,Time.west x 0 ((Time.dial A).tap k)=
      Time.west y 0 ((Time.dial A).tap k)) :
    observe x=observe y ∧ recover A n x=recover A n y := by
  have j : observe x=observe y := by
    rw [observe,observe,header,header]
    simp only [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]
  refine ⟨j,?_⟩
  rw [recover,recover,j]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Odometer.Clock.decode,Odometer.Clock.decode,ih (fun _ l => s _ (by omega)),s k (by omega)]

end Rule30.TrackSpool.Quotient.Delay.Compact.Trace
