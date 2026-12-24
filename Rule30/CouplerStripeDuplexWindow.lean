import Rule30.CouplerStripeDuplexWire

/-! The empty carrier becomes a half-line of zeros at tick six.
A four-way check gives the first changed bits near any active
address. Everything east of its local window remains free. -/
namespace Rule30.WriteChain.Duplex
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem advance {x : Row} {i : Nat} (h : ∀j≤(2:Int)*↑i,x j=stripe j) :
    ∀j≤(2:Int)*↑i,step x j=stripe j := by
  intro j l
  by_cases p : j=2*↑i
  · rw [p,step,h _ (by omega),h _ (by omega),alternating.left,high]
    rfl
  rw [step,h _ (by omega),h _ l,h _ (by omega)]
  exact congrFun alternating.stable _

private theorem west (t : Nat) : ∀j≤(2:Int)*↑(0:Nat),run base t j=stripe j := by
  induction t with
  | zero => exact fun _ l => if_pos (by omega)
  | succ t ih => exact advance ih

private theorem period6 (t : Nat) (j : Int) (l : 11+↑t≤j) :
    run base t (j+6)=run base t j := by
  induction t generalizing j with
  | zero =>
    rw [run,base,base,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),carrier,carrier]
    exact congrArg (fun r : Int => decide (r=2 ∨ r=4))
      (show (j+6-11)%6=(j-11)%6 by omega)
  | succ t ih =>
    rw [run,step,step,show j+6-1=j-1+6 by omega,show j+6+1=j+1+6 by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem close : ∀i : Fin 22,run base 6 (↑i.val+1)=
    if (↑i.val:Int)+1≤12 then stripe (↑i.val+1) else false := by decide +kernel

theorem cleared (j : Int) :
    run base 6 j=if j≤12 then stripe j else false := by
  have low (i : Int) (a : 1≤i) (b : i≤22) : run base 6 i=if i≤12 then stripe i else false := by
    let u : Fin 22 := ⟨(i-1).toNat,by omega⟩
    have v := close u
    rw [show (↑u.val:Int)+1=i by dsimp [u];omega] at v
    exact v
  by_cases e : j≤0
  · rw [if_pos (by omega)]
    exact west _ _ (by omega)
  by_cases f : j≤22
  · exact low _ (by omega) f
  have p (n : Nat) : run base 6 (17+↑n)=false := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n<6
      · rw [low _ (by omega) (by omega),if_neg (by omega)]
      rw [show (17:Int)+↑n=17+↑(n-6:Nat)+6 by omega,period6 _ _ (by omega),ih _ (by omega)]
  rw [if_neg (by omega),show j=17+↑(j-17).toNat by omega]
  exact p _

def localRow (s : Bits) : Row := fun j =>
  if j=6 then s.1 else if j=7 then s.2 else carrier j

def startAt (s : Bits) : Int := if s.1 then 4 else 5
def value (s : Bits) := s.1 && s.2
def tag (s : Bits) (j : Int) :=
  decide (j=startAt s ∨ j=startAt s+1 ∨ j=startAt s+3 ∧ value s=true)

private theorem check : ∀a b : Bool,∀j : Fin 9,
    (a,b)≠(false,false) → (↑j.val:Int)≤startAt (a,b)+3 →
    run (localRow (a,b)) 6 j.val=tag (a,b) j.val := by decide +kernel

theorem shifted {x y : Row} {d a b : Int} (h : ∀j,a≤j → j≤b → x (d+j)=y j)
    (t : Nat) (j : Int) (l : a+↑t≤j) (r : j+↑t≤b) :
    run x t (d+j)=run y t j := by
  induction t generalizing j with
  | zero => exact h _ (by omega) (by omega)
  | succ t ih =>
    rw [run,run,step,step,show d+j-1=d+(j-1) by omega,
      show d+j+1=d+(j+1) by omega,ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

theorem First.zone {p : Code} {k : Nat} (h : First p k) :
    ∀j : Int, -6≤j → j≤14 → wire p (origin k+j)=localRow (p k) j := by
  intro j l r
  have v := h.positive
  by_cases a : j=6
  · rw [a,(pins _ _).1];rfl
  by_cases b : j=7
  · rw [b,(pins _ _).2];rfl
  have d : wire p (origin k+j)=base (origin k+j) := by
    by_cases g : j≤5
    · exact h.ahead _ (by omega)
    rw [wire]
    rw [if_neg (by unfold origin;omega),if_neg (by unfold origin;omega),
      if_neg (by unfold origin;omega)]
  rw [d,base,if_neg (by unfold origin;omega),if_neg (by unfold origin;omega),localRow,
    if_neg a,if_neg b,carrier,carrier]
  exact congrArg (fun r : Int => decide (r=2 ∨ r=4))
    (show (origin k+j-11)%6=j%6 by unfold origin;omega)

theorem First.window {p : Code} {k : Nat} (h : First p k) (j : Int)
    (l : 0≤j) (r : j≤startAt (p k)+3) :
    run (wire p) 6 (origin k+j)=tag (p k) j := by
  have u : startAt (p k)≤5 := by unfold startAt;split <;> omega
  rw [shifted h.zone 6 j (by omega) (by omega)]
  let i : Fin 9 := ⟨j.toNat,by omega⟩
  have a := check (p k).1 (p k).2 i h.live (by change (↑i.val:Int)≤startAt (p k)+3;dsimp [i];omega)
  rw [show (↑i.val:Int)=j by dsimp [i];omega] at a
  exact a

end Rule30.WriteChain.Duplex
