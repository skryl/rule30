import Rule30.DoubleLiveRouteTripleCore

/-!
Effective finite encoding of the three trains. The established
alternating-tail estimate applies to any eventually high column.
-/
namespace Rule30.Two.Grid.Triple
open Double.Live

structure Job where
  tape : Tape
  bound : Nat
  stop : ∀ n, bound≤n → tape n=idle

def Job.radius (s : Job) := 1+256*s.bound

private def left : Period := ⟨[true,false],by decide⟩
private def right : Period := ⟨[false],by decide⟩

private theorem left_bit (n : Nat) : left.read n=decide (n%2=0) := by
  have t : ∀ i : Fin 2, left.bits.get i=decide (i.val=0) := by decide
  exact t ⟨n%2,by omega⟩

def encoding (load : List Bool → Job) : Encoding where
  left := left
  right := right
  start w := -↑(load w).radius
  data w := pack (level (load w).tape) (load w).radius

theorem encoded (load : List Bool → Job) (w : List Bool) :
    Fits ((encoding load).row w) (load w).tape := by
  let s := load w
  intro i
  rw [Encoding.row]
  change (if (-↑i:Int)< -↑s.radius then left.read ((-↑s.radius:Int)- -↑i-1).toNat else
    let j := ((-↑i:Int)- -↑s.radius).toNat
    if h : j<(pack (level s.tape) s.radius).length then
      (pack (level s.tape) s.radius).get ⟨j,h⟩
    else right.read (j-(pack (level s.tape) s.radius).length))=west (level s.tape) i 0
  split
  · have quiet (j : Nat) (l : 0+64*s.bound≤j) : level s.tape j=true := by
      rw [level,s.stop _ (by omega)]
      simp [pulse,idle]
    rw [left_bit,alternating _ _ _ quiet i (by unfold Job.radius at *;omega)]
    unfold Job.radius
    rw [show ((-↑(1+256*s.bound:Nat):Int)- -↑i-1).toNat%2=i%2 by
      unfold Job.radius at *;omega]
  rw [dif_pos (by rw [pack_eq,List.length_ofFn];omega),List.get_eq_getElem]
  simp only [pack_eq,List.getElem_ofFn]
  rw [show s.radius-(-↑i- -↑s.radius:Int).toNat=i by omega]

end Rule30.Two.Grid.Triple
