import Rule30.MovingReelReturn
import Rule30.RoutingSync

/-! A period-fourteen field supplies a permanent pair of high
pins. The common field also supports finite prefixes of other
commands, including the generation of the first triple. -/
namespace Rule30.MovingReel
open Routing.Op (LeftEq Pins preserve readied recover shield)
open Routing.Sync (slide Mark Strip undo)

def field (s : Int) : Row := fun i => (14945:Nat).testBit ((s-i)%14).toNat

theorem field.period (s i : Int) : field s (i-14)=field s i := by
  rw [field,field,show (s-(i-14))%14=(s-i)%14 by omega]

theorem field.shift (s : Int) : step (field s)=field (s+5) := by
  have h : ∀ v : Fin 14, localRule (field v.val (-1)) (field v.val 0) (field v.val 1)=
      field (↑v.val+5) 0 := by decide +kernel
  funext i
  let v : Fin 14 := ⟨((s-i)%14).toNat,by omega⟩
  have t := h v
  have m : (v.val:Int)=(s-i)%14 := by unfold v;simp;omega
  unfold field at t
  unfold step field
  rw [m,show ((s-i)%14 - -1)%14=(s-(i-1))%14 by omega,
    show ((s-i)%14-0)%14=(s-i)%14 by omega,
    show ((s-i)%14-1)%14=(s-(i+1))%14 by omega,
    show ((s-i)%14+5-0)%14=(s+5-i)%14 by omega] at t
  exact t

theorem field.orbit (s : Int) (t : Nat) : Rule30.run (field s) t=field (s+5*↑t) := by
  induction t with
  | zero => simp [Rule30.run]
  | succ t ih => rw [Rule30.run,ih,field.shift,show s+5*↑t+5=s+5*↑(t+1) by omega]

def stock : Row := fun j =>
  if j< -20 then field 7 j else if j<0 then (903530:Nat).testBit (j+20).toNat else false

theorem stock.present : (carry true true).Present stock := by
  have q : ∀ i : Fin 8, (carry true true).bits.testBit i.val=stock (-8+i.val) := by decide
  intro i h
  exact q ⟨i,h⟩

theorem stock.turn : LeftEq (after stock) stock := by
  have z : ∀ v : Fin 22, after stock (-1-↑v.val)=stock (-1-↑v.val) := by decide +kernel
  intro i l
  by_cases h : i≥ -22
  · have a := z ⟨(-1-i).toNat,by omega⟩
    simpa only [show -1-↑(-1-i).toNat=i by omega] using a
  have q : run stock 5 (i-3)=run (field 7) 5 (i-3) := by
    apply light_cone
    intro j _ g
    exact if_pos (by omega)
  rw [after,q,field.orbit,stock,if_pos (by omega),field,field,
    show ((7+5*↑(5:Nat))-(i-3))%14=(7-i)%14 by omega]

def Ones (p : Pairs) (n : Nat) := ∀ j, n≤j → p j=(true,true)

variable {p : Pairs} {n : Nat}

theorem Ones.stocked (h : Ones p n) : LeftEq (deck p n) stock := by
  have g (m k : Nat) (l : n≤k) : Pins (deck p k) (8*m) stock := by
    induction m generalizing k with
    | zero => intro i u v;omega
    | succ m ih =>
      have r := deck.load p k
      rw [h k l] at r
      have a := readied (carry.safe true true) r
      rw [show 8*(m+1)=8+8*m by omega]
      apply recover (carry.safe true true) a.1 stock.present (n:=8*m)
      rw [carry.turn,carry.turn]
      intro i lo hi
      have y := a.2 i hi
      rw [carry.turn] at y
      rw [y,stock.turn i hi,ih (k+1) (by omega) i lo hi]
  intro i l
  exact g (-i).toNat n (by omega) i (by omega) l

end Rule30.MovingReel
