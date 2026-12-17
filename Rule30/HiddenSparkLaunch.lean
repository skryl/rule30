import Rule30.HiddenSparkInput

/-!
No input supplied after launch. In three cases the entire row
repeats in the eastern frame. In the fourth a moving front arrives
at the tape. The same prefix calculation works for every tape.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay
open Ruler (frame)

variable {a b : Bool} {t : Nat}

theorem reset (w : Data) (h : (a && b)=false) :
    frame (seed w a b) 17=seed w a b := by
  have e : play (packed a b) 17%2^140=packed a b%2^140 := by
    cases a <;> cases b <;> first | contradiction | decide +kernel
  funext j
  by_cases left : j<0
  · rw [plain _ _ _ _ _ (by omega),untouched _ _ _ _ (by omega)]
    rfl
  by_cases r : 139<j
  · rw [right _ _ _ _ _ r,untouched _ _ _ _ (by omega)]
    rfl
  have u := ((evolve (header w a b) 17).trim (m:=140) (by decide) e)
    j.toNat (by omega)
  have v := ((header w a b).trim (m:=140) (by decide) rfl) j.toNat (by omega)
  simpa only [show (0:Int)+↑j.toNat=j by omega] using u.trans v.symm

theorem sleep (w : Data) (h : (a && b)=false) (n : Nat) :
    frame (seed w a b) (17*n)=seed w a b := by
  induction n with
  | zero => exact Ruler.origin _
  | succ n ih => rw [Nat.mul_succ,Ruler.add,ih,reset w h]

theorem quiet (w : Data) (h : (a && b)=false) (t : Nat) (j : Int) (l : j≤8) :
    frame (seed w a b) t j=braid (labels w) (t%17) j := by
  have z := Nat.mod_add_div t 17
  rw [Nat.add_comm] at z
  have g := congrFun (Ruler.add (seed w a b) (17*(t/17)) (t%17)) j
  rw [z,sleep w h,plain _ _ _ (t%17) _ (by omega)] at g
  exact g

set_option maxHeartbeats 3000000 in
theorem guards : ∀ i : Fin 119,
    play (packed true true) i.val % 4 = clock false i.val % 4 := by
  decide +kernel

theorem approaching (w : Data) (l : t≤119) : Cold (frame (seed w true true) t) 0 w t := by
  induction t with
  | zero => rw [Ruler.origin];exact below w true true
  | succ t ih =>
    exact (ih (by omega)).next (evolve (header w true true) t) (by omega) (guards ⟨t,l⟩)

theorem launch (w : Data) : Warm (frame (seed w true true) 119) 0 w := by
  have ok : 4<seam.count ∧ seam.width 4≤364-2*119 ∧
      play (packed true true) 119 % 2^(seam.width 4)=seam.value 4 := by decide +kernel
  refine ⟨?_,4,ok.1,(evolve (header w true true) 119).trim ok.2.1 ok.2.2⟩
  intro i l
  exact approaching w (Nat.le_refl 119) i l

def date (n : Nat) := 119+68*n
def site (n : Nat) : Int := 119-10*↑n

theorem travel (w : Data) (n : Nat) :
    Warm (frame (seed w true true) (date n)) (-78*↑n) (fun i => w (i+n)) := by
  rw [date,Ruler.add,show -78*↑n=(0:Int)-78*↑n by omega]
  exact (launch w).travel n

theorem reads (w : Data) (n : Nat) :
    Transfer (seed w true true) (date n) (site n) (w n) := by
  have z := serve (travel w n)
  rw [Nat.zero_add,show -78*(n:Int)+↑(date n)=site n by unfold date site;omega] at z
  exact z

end Rule30.HiddenSpark
