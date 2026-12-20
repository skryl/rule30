import Rule30.LampStopMeterWatch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

/-!
A one-cell departure on periodic material launches the same front as
a completed register. No condition is placed on the data farther east
than the twenty-cell launch region. The all-quiet comparison uses the
unchanged periodic background, not a predetermined firing time.
-/

namespace Field.Machine.Finite.Beacon
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def line (x : Row) (d : Nat) : Tape := fun j => x (↑d-↑j)

theorem physical (x : Row) (d t j : Nat) (l : 2*t≤j) :
    steps (line x d) t j=Rule30.run x t (↑d+↑t-↑j) := by
  induction t generalizing j with
  | zero => simp [steps,line,Rule30.run]
  | succ t ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
    rw [Nat.add_comm 2 j,steps,push,ih _ (by omega),ih _ (by omega),ih _ (by omega),
        Rule30.run,Rule30.step,localRule]
    congr 1
    · congr 1; omega
    · congr 1 <;> congr 1 <;> omega

def Launch (x : Row) (m : Nat) :=
  (∀j : Int,j≤20*↑m → x j=wallpaper j) ∧
  (∀r : Fin 20,x (20*↑m+20-↑r.val)=(0xf9ba8:Nat).testBit r.val)

variable {x : Row} {m : Nat}

theorem ready (h : Launch x m) (q : Nat) :
    State (line x (q+22+20*m)) (q+22) 0 false := by
  have d : Window (line x (q+22+20*m)) (q+2) (18+2) (0xf9ba8:Nat).testBit := by
    intro i l
    rw [line,show (↑(q+22+20*m:Nat):Int)-↑(q+2+i:Nat)=20*↑m+20-↑i by omega]
    exact h.2 ⟨i,l⟩
  refine ⟨rfl,⟨free_ok (Range.inside d) (by decide +kernel)⟩,?_⟩
  funext j
  rw [drop,line,h.1 _ (by omega),wallpaper]
  have g : ∀r : Fin 20,
      picture r 0=(Ripple.code true false).testBit r := by decide +kernel
  rw [show (-((↑(q+22+20*m:Nat):Int)-↑(q+22+j:Nat))%20).toNat=j%20 by omega]
  exact g ⟨j%20,by omega⟩

theorem transmitted (h : Launch x m) (t : Nat) (l : t≤12+30*m) :
    Rule30.run x t 0=(beat 0 t ^^ decide (t=12+30*m)) := by
  have f := ontime (by omega) (ready h t) (5*m) t (by simp [due];omega)
  rw [show t+22+4*(5*m)+t=t+22+20*m+t by omega,physical _ _ _ _ (by omega),
      show (↑(t+22+20*m:Nat):Int)+↑t-↑(t+22+20*m+t:Nat)=0 by omega] at f
  rw [f,answer,beat,beat,show (t+24*(5*m))%30=(t+24*0)%30 by omega,
    show due (5*m) 0 false=12+30*m by simp [due];omega]

theorem triggered (h : Launch x m) : First x (5+30*m) false := by
  have a := alarm (x:=x) (s:=12+30*m) (c:=false) (by simp) (transmitted h)
  rwa [show 12+30*m-7=5+30*m by omega] at a

end Field.Machine.Finite.Beacon
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
