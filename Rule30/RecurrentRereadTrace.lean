import Rule30.RecurrentRereadBoard

/-!
At a checkpoint, every stored low output supplies a separate gate
1,411 ticks later. The gate commands another 416 ticks later.
Independent comparison masks can be applied at the stored cells
and at the first receivers. A single mask on storage is retained
through arbitrarily many further checkpoints.
-/
namespace Rule30.Recurrent.Reread
open Append (Kind kind future panel fetch)

theorem value (x : Row) (m n i : Nat) (le : i ≤ n)
    {p : Kind → Int} (u : Near p) (e : Mask) :
    write x m n p e (atSite m i p) = (x (atSite m i p) ^^ e i) := by
  have a := u (kind m i)
  have f := write_near x m n i le u e _ a.1 (by omega)
  cases h : e i
  · rw [h] at f
    rw [Bool.xor_false]
    exact f
  · rw [h] at f
    simp [Dual.mark,toggle] at f
    rw [Bool.xor_true]
    exact f

theorem pending (ps : List Dual.Command) (a b : Bool) (n i r : Nat) (le : i ≤ n)
    (e : Mask) :
    let m := ps.length
    let x := panel ps a b n
    let y := future (write x m n low e) m n r
    Region (fetch y m i) (edit (output ps a b i) (kind m i) (e i)) := by
  dsimp only
  intro j lo hi
  rw [persist (write_blank (Append.blank _ _ _ _) _ _ low_near e) le _ _ _ lo,
    write_near _ _ _ _ le low_near e _ lo hi]
  have f := prior_region ps a b n i le j lo hi
  cases d : e i <;> simp [edit,Dual.mark,toggle,low,f]

theorem fetch_frame (x : Row) (m i t : Nat) :
    fetch (Ruler.frame x t) m i = Ruler.frame (fetch x m i) t := by
  funext j
  unfold fetch
  rw [Line.translated_right]

theorem route_second (y : Row) (m n i : Nat) (le : i ≤ n) (f : Mask) :
    Ruler.frame (write (reply y) m n point f) 416 (atSite m i point-608) =
    second (fetch y m i) (kind m i) (f i) (point (kind m i)-608) := by
  have a := bounds (kind m i)
  rw [atSite,show point (kind m i)-offset m i-608=point (kind m i)-608-offset m i by omega]
  change fetch (Ruler.frame (write (reply y) m n point f) 416) m i _ = _
  rw [fetch_frame,second,send,show reply (fetch y m i) = fetch (reply y) m i from (fetch_frame y m i 1411).symm]
  unfold Ruler.frame
  apply light_cone
  intro j lo hi
  exact write_near (reply y) m n i le point_near f j (by omega) (by omega)

theorem batch (ps : List Dual.Command) (a b : Bool) (n i r : Nat) (le : i ≤ n)
    (e f : Mask) :
    let m := ps.length
    let x := panel ps a b n
    let y := future (write x m n low e) m n r
    let z := reply y
    let u := write z m n point f
    let v := x (atSite m i low) ^^ e i
    y (atSite m i low) = v ∧
    z (atSite m i point) = v ∧
    u (atSite m i point) = (v ^^ f i) ∧
    Ruler.frame u 416 (atSite m i point-608) = (v ^^ f i) := by
  let m := ps.length
  let x := panel ps a b n
  let y := future (write x m n low e) m n r
  let k := kind m i
  have a1 : y (atSite m i low) = (x (atSite m i low) ^^ e i) := by
    have h := persist (write_blank (Append.blank ps a b n) m n low_near e) le m r
      _ (low_range k).1
    exact h.trans (value x m n i le low_near e)
  have a2 : x (atSite m i low) = output ps a b i (low k) := by
    have := low_range (kind m i)
    exact prior_region ps a b n i le _ this.1 (by omega)
  have p := transfer (pending ps a b n i r le e) k (f i)
  have q := local_read ps a b i (e i) (f i)
  have b1 : reply y (atSite m i point) = (x (atSite m i low) ^^ e i) := by
    rw [a2]
    change fetch (Ruler.frame y 1411) m i (point k) = _
    rw [fetch_frame]
    exact p.1.trans q.1
  refine ⟨a1,b1,(value (reply y) m n i le point_near f).trans (congrArg (· ^^ f i) b1),?_⟩
  exact (route_second y m n i le f).trans
    (p.2.trans (q.2.trans (congrArg (fun v => v ^^ e i ^^ f i) a2.symm)))

theorem ordinary (ps : List Dual.Command) (a b : Bool) (n i : Nat) (le : i ≤ n) :
    let x := panel ps a b n
    let m := ps.length
    Ruler.frame x 1411 (atSite m i point) = x (Append.address m i false) ∧
    Ruler.frame x 1827 (atSite m i point-608) = x (Append.address m i false) := by
  have u := batch ps a b n i 0 le none none
  simp only [unedited,Append.future,reply,show (1827:Nat)=1411+416 by rfl,
    Ruler.add] at u ⊢
  simp only [none,Bool.xor_false] at u
  exact ⟨u.2.1,u.2.2.2⟩

end Rule30.Recurrent.Reread
