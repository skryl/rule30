import Rule30.GridProductBranch

/-!
Pass from single sites to the operations that Rule 30 actually
executes. A prediction of the keep bit yields a prediction of the
branch by varying one suffix digit. Neither tape needs advance
knowledge of the branch decision.
-/
namespace Rule30.Grid.Product.Memory
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
variable {σ : Type}

/-- Include the current three digits and use blank data thereafter. -/
def operation (m : Nat) (p : Data) (k t : Nat) (x y : Digits) :=
  op (view m p (join (t+2) (join k x y) (fun _ => false)) t)

theorem exact_op (m : Nat) (p : Data) (k t : Nat) (x y : Digits) :
    operation m p k t x y=op (view m p (join k x y) t) := by
  have e : Same (join (t+2) (join k x y) (fun _ => false)) (join k x y) (t+3) :=
    fun i l => if_pos (by omega)
  have r (i : Int) (g : -2≤i) :
      view m p (join (t+2) (join k x y) (fun _ => false)) t i=
      view m p (join k x y) t i :=
    light_cone (fun j l _ => initial_prefix m p e _ (by omega))
  rw [operation,op,op,r _ (by decide),r _ (by decide),r _ (by decide),
    r _ (by decide),r _ (by decide),r _ (by decide)]

theorem used (m : Nat) (p : Data) (k s : Nat) (x y : Digits) :
    let t := whenAt k s
    let z := Wire.Head.flip y (t+1)
    ((operation m p k t x y).keep ^^ (operation m p k t x z).keep)=
      !observed m p 2 k s x y := by
  let t := whenAt k s
  have e : join k x (Wire.Head.flip y (t+1))=Wire.Head.flip (join k x y) (t+1) := by
    funext j
    by_cases b : j=t+1
    · simp [join,Wire.Head.flip,b,show ¬t+1≤k by unfold t whenAt;omega]
    simp [join,Wire.Head.flip,b]
  dsimp only
  rw [exact_op,exact_op,←address_read]
  change ((op (view _ _ _ t)).keep ^^ (op (view _ _ (join k x (Wire.Head.flip y (t+1))) t)).keep)=_
  rw [e]
  exact (second m p (join k x y) t).2.2

/-- This prediction concerns only whether an edit at the preceding
result would affect the next output. The value can be read directly
in the current row, without making the edit. -/
def Predicts (m : Nat) (p : Data) (k t : Nat) (store : Digits → σ)
    (decode : σ → Nat → Digits → Bool) : Prop :=
  ∀ x y, decode (store x) t y=(operation m p k t x y).keep

def compareAt (k : Nat) (decode : σ → Nat → Digits → Bool) (q : σ) (s : Nat) (y : Digits) :=
  let t := whenAt k s
  !(decode q t y ^^ decode q t (Wire.Head.flip y (t+1)))

theorem recovers {m k s : Nat} {p : Data} {store : Digits → σ}
    {decode : σ → Nat → Digits → Bool}
    (ok : Predicts m p k (whenAt k s) store decode) :
    Correct m p 2 k s store (compareAt k decode) := by
  intro x y
  dsimp only [compareAt]
  rw [ok x y,ok x _,used,Bool.not_not]

/-- For each of infinitely many windows, every tick tested here is
the start of an actual gate using the preceding result. -/
theorem enable_capacity {m L h : Nat} {p : Data} (l : start m 2 L≤2^h)
    (store : Digits → σ) (decode : σ → Nat → Digits → Bool)
    (pool : List σ) (cover : ∀ x,store x∈pool)
    (ok : ∀ i≤L, Predicts m p (cut L) (whenAt (cut L) (waitFor m 2 L h+i)) store decode) :
    L+1≤pool.length :=
  capacity (p:=p) l store (compareAt _ decode) pool cover
    (fun i g => recovers (ok i g))

end Rule30.Grid.Product.Memory
