import Rule30.HiddenTileCurtainPeriod

/-!
For an ultimately periodic stream, encode one fixed left period and
one fixed right period. Every input word of the specified first-query
length uses those same tails. The left period can depend on the
subsequent stream and the first length and threshold.
-/
namespace Rule30.HiddenTile.Curtain.Stream
open Diagonal.Packets
open Restart (Bits)

def base (x : Row) (a : Int) (w : Nat) := a-↑(offsets x a w).1
def period (x : Row) (a : Int) (w : Nat) := (offsets x a w).2-(offsets x a w).1

theorem pos (x : Row) (a : Int) (w : Nat) : 0<period x a w := by
  have := (bounded x a w).1
  unfold period
  omega

def west (x : Row) (a : Int) (w : Nat) : Period where
  bits := List.ofFn fun j : Fin (period x a w) => x (base x a w-1-↑j.val)
  positive := by rw [List.length_ofFn];exact pos _ _ _

theorem western {x : Row} {a : Int} {w : Nat} (d : Spatial.Determined x a w) (u : Nat) :
    (west x a w).read u=x (base x a w-1-↑u) := by
  have p := pos x a w
  have r : ∀ i, i≤base x a w → x (i-↑(period x a w))=x i := repeats d
  simp only [west,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases b : u<period x a w
    · rw [Nat.mod_eq_of_lt b]
    rw [Nat.mod_eq_sub_mod (by omega : period x a w≤u),ih _ (by omega),
      show base x a w-1-↑u=base x a w-1-↑(u-period x a w)-↑(period x a w) by omega,
      r _ (by omega)]

def input (s : Program) (v : Bits) : Program
  | 0 => ⟨v,(s 0).threshold⟩
  | n+1 => s (n+1)

theorem plain (s : Program) : input s (s 0).word=s := by
  funext n
  cases n <;> rfl

theorem nextInput (s : Program) (v : Bits) : next (input s v)=next s := rfl

def seed (s : Program) (n : Nat) : Encoding :=
  let x := material s
  let a := level (elapsed s n)
  let w := 2*elapsed s n
  { left := west x a w
    right := Station.code.right
    start := fun _ => base x a w
    data := fun v => List.ofFn fun j : Fin (top (extent s)-base x a w).toNat =>
      material (input s v) (base x a w+↑j.val) }

variable {s : Program} {k n : Nat}

theorem unchanged (s : Program) (v : Bits) (l : v.length=(s 0).word.length)
    (i : Int) (h : i<port (s 0).threshold (s 0).word.length) :
    material (input s v) i=material s i := by
  rw [unfoldRow (input s v),unfoldRow s,load,load,plant,plant,nextInput,input]
  dsimp only
  rw [l,if_pos h,if_pos h]

theorem ready (lt : k<n) (r : atQuery s n=atQuery s k) (v : Bits)
    (l : v.length=(s 0).word.length) : State (input s v) ((seed s n).row v) := by
  have d := determined lt r
  let a := level (elapsed s n)
  let w := 2*elapsed s n
  let u := base (material s) a w
  have h : u≤port (s 0).threshold (s 0).word.length := by
    have f : time (s 0).threshold (s 0).word.length≤elapsed s n := by
      cases n with
      | zero => omega
      | succ n => rw [elapsed];unfold delay;omega
    unfold u base a level port
    omega
  intro i hi
  change i<top (extent (input s v)) at hi
  rw [show extent (input s v)=extent s by change size v.length=size _;rw [l]] at hi
  rw [Encoding.row]
  dsimp only [seed]
  split
  · rename_i b
    change i<u at b
    rw [western d,unchanged s v l i (by omega)]
    congr 1
    change u-1-↑(u-i-1).toNat=i
    omega
  rename_i b
  change ¬i<u at b
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    change u+↑(i-u).toNat=i
    omega
  rename_i q
  simp only [List.length_ofFn] at q
  change ¬(i-u).toNat<(top (extent s)-u).toNat at q
  omega

theorem encoded (lt : k<n) (r : atQuery s n=atQuery s k) (v : Bits)
    (l : v.length=(s 0).word.length) :
    detector.eventually ((seed s n).row v) ↔ ∃ j, (input s v j).reports :=
  detects (ready lt r v l)

theorem finite (lt : k<n) (r : atQuery s n=atQuery s k) :
    detector.eventually ((seed s n).row (s 0).word) ↔ ∃ j, (s j).reports := by
  rw [encoded lt r _ rfl,plain]

end Rule30.HiddenTile.Curtain.Stream
