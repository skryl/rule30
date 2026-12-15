import Rule30.CompassQueueFlareEncoding
import Rule30.CompassQueueFlareRelay

/-! A single departure from the periodic word two sites below
the retained Queue tap selects that tap as an active-low input.
All higher sites belong to the actual Queue. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Pulse (Word)
open CTS (Program)
open Center (word_bit)
open Center.Reverse (word short)

def point (n r : Nat) := terminal (remote n r)

def span (n r : Nat) := (point n r-(site n+4)).toNat

def spacer (n r : Nat) : Word :=
  List.ofFn fun i : Fin (span n r) =>
    if i.val+2=span n r then true else bit (51+↑i.val)

theorem length (n r : Nat) : cut n (spacer n r)=point n r := by
  rw [cut,spacer,List.length_ofFn]
  unfold span point terminal remote gate site
  omega

theorem corridor (p : Program) (w : Word) (n k r : Nat)
    (i : Int) (h : i<point n r) :
    row p w n k (spacer n r) i=
      if i=point n r-2 then true else bit (47+(i-site n)) := by
  rw [row,length]
  by_cases s : i<site n+4
  · rw [if_pos s,if_neg (by unfold point terminal remote gate site at *;omega)]
  have b : (i-(site n+4)).toNat<(spacer n r).length := by
    rw [spacer,List.length_ofFn]
    unfold span
    omega
  rw [if_neg s,if_pos h,List.getElem?_eq_getElem b]
  simp only [Option.getD_some,spacer,List.getElem_ofFn]
  simp only [show ((i-(site n+4)).toNat+2=span n r)=(i=point n r-2) by
    apply propext;unfold span;omega]
  rw [show 51+↑(i-(site n+4)).toNat=47+(i-site n) by omega]

theorem pin (p : Program) (w : Word) (n k r : Nat) :
    (code p n k (spacer n r)).row w (point n r)=install p 0 w ((panel p).tap k) := by
  rw [encoded,←retained p w n k (spacer n r) _ (Int.le_refl _),offset,length,Int.sub_add_cancel]

theorem socket (p : Program) (w : Word) (n k r : Nat) :
    Socket ((code p n k (spacer n r)).row w) (remote n r) := by
  rw [encoded]
  let a := gate (remote n r)
  have g (i : Int) (b : i<a+7) :
      row p w n k (spacer n r) i=if i=a+5 then true else bit (18+(i-a)) := by
    rw [corridor _ _ _ _ _ _ b,show point n r-2=a+5 by unfold point terminal a;omega,
      same (i:=47+(i-site n)) (j:=18+(i-a)) (by unfold a gate remote site;omega)]
  constructor
  · intro i hi
    rw [g i (by unfold a;omega),if_neg (by unfold a;omega)]
  have z : ∀ j : Fin 7,
      (if j.val=5 then true else bit (18+↑j.val))=(48:Nat).testBit j.val := by
    decide +kernel
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases u : i<7
  · rw [word_bit _ _ u,g _ (by unfold a;omega)]
    simp only [show gate (remote n r)+↑i=a+5 ↔ i=5 by unfold a;omega,
      show gate (remote n r)+↑i-a=(i:Int) by unfold a;omega]
    exact z ⟨i,u⟩
  have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt u)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) h),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 48<2^7) h)]

theorem wired (p : Program) (w : Word) (n k r : Nat) :
    rings ((code p n k (spacer n r)).row w) ↔
      install p 0 w ((panel p).tap k)=false := by
  rw [←pin p w n k r]
  exact (socket p w n k r).exact

theorem delay (p : Program) (w : Word) (n k r : Nat)
    (b : install p 0 w ((panel p).tap k)=false) :
    let x := (code p n k (spacer n r)).row w
    firstLow x (site n) (21+26*r) ∧ first x (26*(remote n r+1)) := by
  rw [←pin p w n k r] at b
  exact ⟨(socket p w n k r).wait b,(socket p w n k r).sent b⟩

def markTap (u : Word) := limit 0 u+1

theorem record (p : Program) (u v : Word) :
    install p 0 (u++v) ((panel p).tap (markTap u))=
      (install p 0 u ((panel p).tap (markTap u)) ^^ decide (v.head?=some true)) := by
  rw [install,install,Panel.deck,Panel.deck,added,
    show 2^(limit 0 u)*body v+launch 0 u=launch 0 u+2^(markTap u)*(body v/2) by
      rw [markTap,Nat.pow_succ,Nat.mul_assoc,twice,Nat.add_comm]]
  rw [(panel p).stride]
  have e : body v/2%2=1 ↔ v.head?=some true := by
    cases v with
    | nil => decide
    | cons b w => cases b <;> simp [body,Bool.toNat] <;> omega
  rw [decide_eq_decide.mpr e]

theorem sample (p : Program) (u v : Word) (n r : Nat)
    (b : install p 0 u ((panel p).tap (markTap u))=true) :
    rings ((code p n (markTap u) (spacer n r)).row (u++v)) ↔ v.head?=some true := by
  rw [wired,record,b]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
