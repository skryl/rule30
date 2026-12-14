import Rule30.Quad.HiddenBits

/-!
Isolation holds through the whole triggered computation. No choice of
the other records can alter any site of the controller or receiver,
even when the enable bit is on. The other records execute their own
ordinary two-state orbits.
-/
namespace Rule30.Quad.Hidden
open Ruler (frame add)
open Packet Plan.Packed

private theorem margin (a b : Bool) : agree 48 (code a) (code b)=true := by
  decide +revert +kernel

private theorem boundary (m q : Row) (t : Nat) (j : Int) (lo : 372≤j) (hi : j≤374) :
    frame (bank m) t j=frame (bank q) t j := by
  have early (a b : Row) (s : Nat) (h : s<23) :
      frame (bank a) s j=frame (bank b) s j := by
    have ha := (block a 1).replace (m:=48) (b:=code (b 1)) (by decide) (margin _ _)
    apply light_cone
    intro r l u
    have c := ha (r-372).toNat (by omega)
    have d := block b 1 (r-372).toNat (by omega)
    rw [show 372*1+↑(r-372).toNat=r by omega] at c d
    exact c.symm.trans d
  induction t using Nat.strongRecOn generalizing m q with
  | ind t prev =>
    by_cases h : t<23
    · exact early m q t h
    rw [show t=23+(t-23) by omega,add,add,move,move]
    exact prev _ (by omega) _ _

theorem isolate {x y m q : Row} {u : Bool}
    (a : High x m u) (b : High y q u) (input : m 0=q 0)
    (low : ∀ j<0,x j=y j) (t : Nat) : ∀ j≤372,frame x t j=frame y t j := by
  induction t with
  | zero =>
    rw [Ruler.origin,Ruler.origin]
    intro j hj
    by_cases h : j<0
    · exact low _ h
    rw [a _ (by omega),b _ (by omega),source,source]
    split
    · rfl
    rw [bank,bank,show j/372=0 by omega,input]
  | succ t ih =>
    have same (k : Int) (hk : k≤374) : frame x t k=frame y t k := by
      by_cases h : k≤372
      · exact ih _ h
      rw [a.high _ _ (by omega),b.high _ _ (by omega),boundary m q t k (by omega) hk]
    intro j hj
    have tick (z : Row) : frame z (t+1) j =
        localRule (frame z t j) (frame z t (j+1)) (frame z t (j+2)) := by
      simp only [frame,run,step];congr 1 <;> congr 1 <;> omega
    rw [tick,tick,ih _ hj,same _ (by omega),same _ (by omega)]

theorem independent {m q : Row} (input : m 0=q 0) (u : Bool) (t : Nat) :
    ∀ j≤372,frame (seed m u) t j=frame (seed q u) t j := by
  apply isolate (high m u) (high q u) input
  intro j h
  rw [seed,seed,if_pos h,if_pos h]

theorem retained {m x : Row} {u : Bool} (h : High x m u) (n : Nat) (i : Int) (pos : 0<i) :
    frame x (23*n) (372*i+328)=(m i ^^ decide (n%2=1)) := by
  rw [h.high _ _ (by omega),read]

end Rule30.Quad.Hidden
