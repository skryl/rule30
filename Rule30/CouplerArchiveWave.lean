import Rule30.CouplerArchiveBarrier

/-! A return on a sufficiently wide eastern prefix would make the
entire western field spatially periodic right up to the command cut. -/
namespace Rule30.Coupler.Archive
open Center.Reverse (word short crop tail)
open Center (word_bit)
open MovingReel.March (station position)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Watched.Control.Motion.Vault.Ray (hop hop_bit nextWidth)
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v p : Nat}

set_option maxHeartbeats 18000000 in
theorem barrier : blocks 55 52 mark=true := by decide +kernel

theorem impossible (e : word x (-52) 52=mark) (h : Travels x) : False := by
  have k := blockedNone h (n:=52) (k:=55) (by decide)
  rw [e,barrier] at k
  exact Bool.noConfusion k

theorem noShift (h : Drive.West x Triple.loop) (g : Drive.West (station x 1) Triple.loop)
    (l : 64≤i) (e : ∀j<0,x j=x (j-i)) : False := by
  apply impossible (x:=view x (-i))
  · rw [Center.words_equal (y:=x) (b:=-52) (fun j k=>by
      rw [view,show -i+(-52+(j:Int))= -52+(j:Int)-i by omega,←e _ (by omega)])]
    exact signature h
  intro r c
  rw [view_run,view,view,show -i+(r-13)= -13+(-i+r) by omega]
  have d := g (-i+r) (by omega)
  rw [←h _ (by omega)] at d
  exact d

private theorem inject (a b c d : Bool) (h : localRule a b c=localRule d b c) : a=d := by
  cases a <;> cases d <;> cases b <;> cases c <;> revert h <;> decide

theorem force (e : run x t (i+t)=run y t (i+t))
    (h : ∀j,i<j → j≤i+2*↑t → x j=y j) : x i=y i := by
  induction t generalizing x y i with
  | zero => simpa [run] using e
  | succ t ih =>
    have u : step x (i+1)=step y (i+1) := by
      apply ih (i:=i+1)
      · rw [show t+1=1+t by omega,run_add,run_add,
          show i+↑(1+t:Nat)=i+1+↑t by omega] at e
        exact e
      intro j l m
      rw [step,step,h (j-1) (by omega) (by omega),h j (by omega) (by omega),
        h (j+1) (by omega) (by omega)]
    rw [step,step,show i+1-1=i by omega,h (i+1) (by omega) (by omega),
      h (i+1+1) (by omega) (by omega)] at u
    exact inject _ _ _ _ u

end Rule30.Coupler.Archive
