import Rule30.DoubleRelayBobbinTrackRetryColumn

/-! Compare an appointed column against the common clock, with no
query to a second column. A collision at distance D from the source
first affects the column d sites west of the source at age D-d.
Both ordinary branches have an exact first mismatch. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

variable (q : Panel)

def clearTo (i : Nat) (x : Row) := ∀z,q.tap i≤z → x z=q.stream 0 z

def collisionAt (i : Nat) (x : Row) := Rightmost x (q.stream 0) (q.tap i)

private theorem odd (i n : Nat) :
    collisionAt q i (q.stream (2^i*(2*n+1))) := by
  constructor
  · have h := q.active i 0
    rw [Nat.mul_zero] at h
    rw [h,q.active,decide_eq_true (by omega : (2*n+1)%2=1)]
    decide
  intro z a
  simpa only [Nat.zero_add] using q.periodic 0 i (2*n+1) z a

theorem vacant (j r k : Nat) :
    clearTo q (j+2) (send q j r k (q.deck j [])) := by
  intro z a
  rw [empty]
  have y := q.periodic 0 (j+3+r) (k+1) z
    (Int.lt_of_lt_of_le (q.decreasing (by omega)) a)
  rwa [Nat.zero_add] at y

theorem occupied (j r k : Nat) (b : Bool) (u : Word) :
    collisionAt q (if b then j+1 else j+2) (send q j r k (q.deck j (b::u))) := by
  let a := 2^r*(k+1)
  have z : 0<a := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
  rw [send,Queue.Panel.deck,q.clock,Queue.formula,Queue.body,echo,←Nat.mul_add]
  cases b
  · have e : 4+2*false.toNat+8*Queue.body u+1+(8*a-1)=
        4*(2*(Queue.body u+a)+1) := by simp;omega
    rw [e,←Nat.mul_assoc,show 2^j*4=2^(j+2) by rw [Nat.pow_add]]
    exact odd ..
  have e : 4+2*true.toNat+8*Queue.body u+1+(8*a-1)=
      2*(2*(2*(Queue.body u+a)+1)+1) := by simp;omega
  rw [e,←Nat.mul_assoc,←Nat.pow_succ]
  exact odd ..

theorem east {x : Row} {i d t : Nat} (h : clearTo q i x) (l : t+d≤q.distance i) :
    run x t (q.source-↑d)=run (q.stream 0) t (q.source-↑d) := by
  have g := q.geometry i
  exact light_cone (fun z a _ => h z (by omega))

theorem ahead {x : Row} {i d t : Nat} (h : collisionAt q i x) (l : t+d<q.distance i) :
    run x t (q.source-↑d)=run (q.stream 0) t (q.source-↑d) := by
  have g := q.geometry i
  exact light_cone (fun z a _ => h.2 z (by omega))

theorem strike {x : Row} {i d : Nat} (h : collisionAt q i x) (l : d≤q.distance i) :
    run x (q.distance i-d) (q.source-↑d) ≠
    run (q.stream 0) (q.distance i-d) (q.source-↑d) := by
  have g := q.geometry i
  rw [show q.source-↑d=q.tap i+↑(q.distance i-d:Nat) by omega]
  exact (Rightmost.after h _).1

theorem incoming (j r k : Nat) (w : Word) :
    q.clear (j+1) (send q j r k (q.deck j w))=true := by
  have e {x : Row} {i : Nat} (g : q.clear i x=true) (l : j+1<i) :
      q.clear (j+1) x=true := by
    obtain ⟨a,b⟩ := (q.blank ..).mp g
    exact (q.blank ..).mpr ⟨a,fun z u v => b _ (Int.lt_trans (q.decreasing l) u) v⟩
  cases w with
  | nil => exact e (clear ..) (by omega)
  | cons b w =>
    cases b
    · exact e (low q j r k w).1 (by omega)
    exact (high q j r k w).1

theorem altered {j t : Nat} {x : Row} (h : Ruler.frame x t=q.deck j [])
    (r k l : Nat) (z : l≤k) :
    let T := origin q j r k t
    collisionAt q (j+2) (view (changed q x j t l T) T) := by
  intro T
  have a := rightmost q x j t l T (Nat.le_of_lt (before q j t l r k z))
  have b : clearTo q (j+2) (Ruler.frame x T) := by rw [fired h];exact vacant q j r k
  exact ⟨by rw [←b _ (Int.le_refl _)];exact a.1,
    fun i m => (a.2 i m).trans (b i (Int.le_of_lt m))⟩

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
