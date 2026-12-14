import Rule30.RecurrentRereadTrace

/-!
Raw input triples at each receiving gate. Each receiver gets the
complement of the stored bit on one of its three inputs. The other
two positions are fixed for its layout.
-/
namespace Rule30.Recurrent.Reread
open Append (Kind kind future panel fetch)
open Rule30.Packet

def inputs : Kind → Bool → Triple
  | .loaded, g => (true,false,!g)
  | .add false, g => (true,!g,false)
  | .add true, g => (!g,true,true)

theorem actual (k : Kind) (g : Bool) :
    localRule (inputs k g).1 (inputs k g).2.1 (inputs k g).2.2 = g := by
  cases k with
  | loaded => cases g <;> rfl
  | add b => cases b <;> cases g <;> rfl

private def packed (k : Kind) (g : Bool) :=
  let z := evolve (word (phase k g)) (tick k-1)
  (z.testBit (cell k),z.testBit (cell k+1),z.testBit (cell k+2))

private theorem table (k : Kind) (g : Bool) : packed k g = inputs k g := by
  cases k with
  | loaded => cases g <;> decide +kernel
  | add b => cases b <;> cases g <;> decide +kernel

theorem Receiver.incoming {x : Row} {k : Kind} {g : Bool} (h : Receiver (start x k) k g) :
    read (Ruler.frame x 1410) (point k) = inputs k g := by
  have := bounds k
  obtain ⟨_,h⟩ := h
  have p := h.data.after (m:=102-2*(tick k-1)) (tick k-1) (by omega)
  have eq : 13*turns k-Append.time k+(tick k-1)=1410 := by
    cases k with
    | loaded => rfl
    | add b => cases b <;> rfl
  have site (n : Nat) (le : n ≤ 2) : Ruler.frame x 1410 (point k+n) =
      (evolve (word (phase k g)) (tick k-1)).testBit (cell k+n) := by
    rw [p _ (by omega)]
    have t := Line.translated_right (Ruler.frame x (13*turns k-Append.time k))
      (tick k-1) (19*(turns k:Int)) (↑(cell k)+(n:Int))
    rw [← Ruler.add,eq] at t
    rw [show point k+n = ↑(cell k)+(n:Int)-19*(turns k:Int) by unfold point;omega,← t]
    rw [Ruler.frame]
    change run (start x k) _ _ = _
    congr 1
    omega
  have b := site 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,Nat.add_zero] at b
  rw [read,b,show point k+1 = point k+↑(1:Nat) by rfl,show point k+2 = point k+↑(2:Nat) by rfl,site 1 (by decide),site 2 (by decide)]
  exact table _ _

theorem gates (ps : List Dual.Command) (a b : Bool) (n i r : Nat) (le : i ≤ n)
    (e : Mask) :
    let m := ps.length
    let x := panel ps a b n
    let y := future (write x m n low e) m n r
    read (Ruler.frame y 1410) (atSite m i point) =
      inputs (kind m i) (x (atSite m i low) ^^ e i) := by
  let m := ps.length
  let x := panel ps a b n
  let k := kind m i
  let y := future (write x m n low e) m n r
  let v := edit (output ps a b i) k (e i)
  have bound := bounds k
  have q := pending ps a b n i r le e
  have a1 : x (atSite m i low) = output ps a b i (low k) := by
    have := low_range (kind m i)
    exact prior_region ps a b n i le _ this.1 (by omega)
  have eq (j : Int) (lo : 0 ≤ j) (hi : j ≤ 2) :
      Ruler.frame y 1410 (atSite m i point+j) = Ruler.frame v 1410 (point k+j) := by
    rw [show atSite m i point+j = point k+j-offset m i by unfold atSite k;omega]
    change fetch (Ruler.frame y 1410) m i (point k+j) = _
    rw [fetch_frame]
    unfold Ruler.frame
    apply light_cone
    intro z lo hi
    exact q z (by omega) (by omega)
  have t := eq 0 (by omega) (by omega)
  rw [Int.add_zero,Int.add_zero] at t
  change read (Ruler.frame y 1410) (atSite m i point) = inputs k (x (atSite m i low) ^^ e i)
  rw [a1,read,t,eq 1 (by decide) (by decide),eq 2 (by decide) (by decide)]
  exact (launch ps a b i (e i)).incoming

end Rule30.Recurrent.Reread
