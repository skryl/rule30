import Rule30.WatchHeadCanalLatchRaw

/-! Four literal input rows of identical width, with period 143
to the west and a blank eastern tail. The upper endpoint and the
stationary alarm are independent of both data bits. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Flare
set_option maxRecDepth 4500

def high (n : Nat) := startRay n+22+↑(length n)+1
theorem highEq (n : Nat) : high n=summit n+↑(length n)+1 := by
  rw [high,summit,delta,fixedTap,show (ref n).d=9 from rfl];omega
def width (n : Nat) := (high n-Flare.site 0).toNat
def input (n : Nat) (w : Tape) := start n (w[0]?.getD false) (w[1]?.getD false)
def code (n : Nat) : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := Flare.site 0
  data w := List.ofFn fun i : Fin (width n) => input n w (Flare.site 0+↑i.val)

variable (n : Nat) (a b : Bool)

theorem extent (w : Tape) : (code n).start w=9 ∧ ((code n).data w).length=width n :=
  by constructor
     · rfl
     · simp only [code,List.length_ofFn]

theorem blank (i : Int) (e : high n≤i) : start n a b i=false := by
  rw [highEq] at e
  have g : (ref n).d+↑(length n)+1≤i+delta n := by unfold summit at e;omega
  rw [upper n a b _ (by have := (bounds n).2;omega),ref,Focus.aged]
  rw [show (ref n).d=(origin n).d from rfl] at g
  rw [(origin n).fixed _ _ (by omega)]
  rw [show (origin n).d=Flare.site 0 from rfl] at g
  rw [show (origin n).x=seed n from rfl]
  rw [seed,if_neg (by omega),zero,decide_eq_false (by omega)]

private theorem assemble (w : Tape) (x : Row) (e : input n w=x)
    (l : Base x (Flare.site 0) 47) (r : ∀i≥high n,x i=false) : (code n).row w=x := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  rw [e]
  split
  · rename_i h
    rw [l _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show Flare.site 0+↑(i-Flare.site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn,width] at h
  rw [r _ (by omega)]
  exact (show ∀k,(⟨[false],by decide⟩ : Period).read k=false by intro k;simp [Period.read]) _

theorem encoded : (code n).row (raw a b)=start n a b :=
  assemble n _ _ rfl (base n a b) (blank n a b)

theorem common (a' b' : Bool) (i : Int) (e : i<142+72*↑(T n)) :
    (code n).row (raw a b) i=(code n).row (raw a' b') i := by
  rw [encoded,encoded,(calibrated n a b).west _ e,(calibrated n a' b').west _ e]

theorem sharedWest (a' b' : Bool) (i : Int) (e : i<post n) :
    run ((code n).row (raw a b)) (epoch n) i=run ((code n).row (raw a' b')) (epoch n) i := by
  rw [encoded,encoded,sameWest _ _ _ _ e,sameWest _ _ _ _ e]

end Rule30.Cable.Latch
