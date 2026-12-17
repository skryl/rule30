import Rule30.GridMemoryInterleave

/-!
One shared date and site for every bit of the interleaved word.
If two data words first differ at i, they can be distinguished by a
common switch assignment which changes only indices i+1 through n.
-/
namespace Rule30.Grid.Interleaved
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
open Wire.Head (differs)
open Transit.Integrals (cube pascal)

theorem ones {t h : Nat} (e : t+1=2^h) {r : Nat} (l : r≤t) :
    pascal r t=true := by
  induction r with
  | zero => rw [pascal]
  | succ r ih =>
    have a : pascal (r+1) (t+1)=false := by
      rw [e,Controlled.Exact.pascal_mod (h:=h) (by omega : r+1<2^h),Nat.mod_self,pascal]
    rw [pascal,ih (by omega)] at a
    exact (show ∀ u : Bool,(u ^^ true)=false → u=true by decide) _ a

def raw (m : Nat) (p : Data) (q t : Nat) (x y : Digits) :=
  run (install m p (mix x y)) t (↑q)

theorem at_site {m n q t i : Nat} {p : Data} {w : Digits} (l : i≤n)
    (e : t=beginTime m+2*n+1+q) :
    output m p (2*i+1) (n-i) t w= !run (install m p w) t (↑q) := by
  rw [output,Ruler.frame,site,show -↑(beginTime m+(2*i+1)+2*(n-i))+↑t=(↑q:Int) by omega]

/-- XOR over the selected switch assignments in both runs. The
choice of their common values outside the test is unrestricted. -/
theorem contrast {m n q t h i : Nat} {x z : Digits} (p : Data) (y : Digits)
    (l : i≤n) (d : differs x z i) (date : t=beginTime m+2*n+1+q) (e : t+1=2^h) :
    let f := fun w => !run (install m p w) t (↑q)
    (cube (2*i+1) (n-i) f (mix x y) ^^ cube (2*i+1) (n-i) f (mix z y))=true := by
  have g := response m p (first d y) (n-i) t
  have a : output m p (2*i+1) (n-i) t=fun w => !run (install m p w) t (↑q) :=
    funext fun _ => at_site l date
  unfold integral at g
  rwa [a,ones e (by omega)] at g

/-- The witness is a pair of ordinary raw bits in two unedited
runs. The later data on the two tapes need not agree. -/
theorem one_cell {m n q t h i : Nat} {x z : Digits} (p : Data) (y : Digits)
    (l : i≤n) (d : differs x z i) (date : t=beginTime m+2*n+1+q) (e : t+1=2^h) :
    ∃ v, Allowed y v i n ∧ raw m p q t x v≠raw m p q t z v := by
  obtain ⟨v,a,b⟩ := separates (contrast p y l d date e)
  rw [show i+(n-i)=n by omega] at a
  exact ⟨v,a,fun g => b (congrArg Bool.not g)⟩

theorem earliest {x z : Digits} {n : Nat} (h : ¬Product.Same x z n) :
    ∃ i,i<n ∧ differs x z i := by
  induction n with
  | zero => exact False.elim (h (fun _ l => by omega))
  | succ n ih =>
    by_cases g : Product.Same x z n
    · refine ⟨n,by omega,?_,g⟩
      intro e
      apply h
      intro i l
      by_cases a : i=n
      · rw [a,e]
      exact g i (by omega)
    obtain ⟨i,l,d⟩ := ih g
    exact ⟨i,by omega,d⟩

theorem identify {m n q t h : Nat} {x z : Digits} {p : Data}
    (date : t=beginTime m+2*n+1+q) (e : t+1=2^h)
    (same : ∀ v, raw m p q t x v=raw m p q t z v) : Product.Same x z (n+1) := by
  apply Classical.byContradiction
  intro a
  obtain ⟨i,l,d⟩ := earliest a
  obtain ⟨v,_,ne⟩ := one_cell p (fun _ => false) (by omega : i≤n) d date e
  exact ne (same v)

end Rule30.Grid.Interleaved
