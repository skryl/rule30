import Rule30.CyclicScanStart

/-! The all-tick fixed detector. The timing stripe and the two
seam tests are those of HiddenTile.Balance. Its placement depends on
length alone. The input bits determine whether the front arrives. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Balance (fires detector)
variable {w : Input} {t : Nat}

theorem before (h : 0<high w) (l : t<deadline w.length) :
    ¬detector.fires (run (board w) t) := by
  rw [fires]
  intro hit
  by_cases z : t+12≤deadline w.length
  · obtain ⟨j,p,r,c,e,f,_⟩ := stage h l
    apply c.clear (-12-↑t) (by
      rw [width_append,show width Balance.tail=234 by decide]
      unfold port at e;omega) (by omega)
    intro i hi
    rw [←upper w t _ (by unfold port;omega)]
    exact hit i hi
  let u := deadline w.length-t
  have sm : 0<u ∧ u<12 := by unfold u;omega
  apply Balance.close ⟨u,sm.2⟩ sm.1
  intro i hi
  change i.val≤u at hi
  have p := hit (12-i.val) (by omega)
  rw [show (-12:Int)-↑t+↑(12-i.val)=port w.length+↑(u-i.val) by unfold port u at *;omega,
    guardBits h l _ (by omega)] at p
  have g : t%17=(17-u)%17 := by unfold u deadline at *;omega
  change lane false (17-u) (↑(u-i.val)-2)=mark.testBit (12-i.val)
  unfold lane clock at p ⊢
  rwa [g] at p

theorem shield (h : 0<high w) (l : t<deadline w.length) :
    Gate.Cold (frame (board w) t) (port w.length) t := by
  have a := guardBits h l 0 (by decide)
  have b := guardBits h l 1 (by decide)
  simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at a b
  rw [Gate.Cold,a,b]
  exact ⟨rfl,rfl⟩

theorem trace (h : 0<high w) (t u : Nat) (e : t+u=deadline w.length) :
    ∀ i : Nat, frame (board w) t (port w.length-↑i-1)=Station.rewind t u i := by
  induction t generalizing u with
  | zero =>
    intro i
    rw [Ruler.origin,board,if_pos (by omega),show u=deadline w.length by omega,
      show (port w.length-(port w.length-↑i-1)-1).toNat=i by omega]
  | succ t ih =>
    exact Station.recover (shield h (by omega)) (y:=Station.rewind (t+1) u) (ih (u+1) (by omega))

theorem stripe (h : 0<high w) (u : Nat) (i : Int) (l : i≤ -7) :
    run (board w) (deadline w.length+u) i=decide (i%2=1) := by
  induction u generalizing i with
  | zero =>
    have z := trace h (deadline w.length) 0 rfl (-i-1).toNat
    rw [frame,port,show -↑(deadline w.length)-↑(-i-1).toNat-1+↑(deadline w.length)=i by omega,
      Station.rewind,Station.target] at z
    rw [Nat.add_zero,z]
    exact decide_eq_decide.mpr (by omega)
  | succ u ih =>
    rw [←Nat.add_assoc,run,step,localRule,ih (i-1) (by omega),ih i l]
    by_cases g : i%2=1
    · rw [decide_eq_true g,decide_eq_false (show (i-1)%2≠1 by omega),Bool.true_or]
      rfl
    rw [ih (i+1) (by omega),decide_eq_false g,decide_eq_true (show (i+1)%2=1 by omega),
      decide_eq_true (show (i-1)%2=1 by omega)]
    rfl

theorem quiet (h : 0<high w) (t : Nat) : ¬detector.fires (run (board w) t) := by
  by_cases l : t<deadline w.length
  · exact before h l
  rw [fires]
  intro bad
  have f := bad 5 (by decide)
  have g := stripe h (t-deadline w.length) (-7) (by decide)
  rw [show deadline w.length+(t-deadline w.length)=t by omega] at g
  rw [frame,show (-12:Int)-↑t+↑(5:Nat)+↑t= -7 by omega,g] at f
  exact Bool.false_ne_true f.symm

theorem alarm (w : Input) : detector.eventually (board w) ↔ high w=0 := by
  constructor
  · rintro ⟨t,q⟩
    exact Nat.eq_zero_of_not_pos fun p => quiet p t q
  intro e;exact ⟨_,positive e⟩

theorem first (w : Input) (t : Nat) :
    Balance.firstAt (board w) t ↔ high w=0 ∧ t=report w.length := by
  constructor
  · rintro ⟨z,a⟩
    have l := (alarm w).mp ⟨t,z⟩
    exact ⟨l,Nat.le_antisymm (a _ (positive l)) (Nat.le_of_not_gt fun g => early l g z)⟩
  rintro ⟨h,rfl⟩
  exact ⟨positive h,fun _ g => Nat.le_of_not_lt fun l => early h l g⟩

end Rule30.CyclicScan
