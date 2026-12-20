import Rule30.LampStopMeterTapGate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 18000000

/-!
Match the tap to a single edited pixel in ordinary physical coordinates.
No reset of the clock or of the input fields is involved. The altered
row has exactly the original data away from that one pixel.
-/

namespace Field.Machine.Finite.Beacon.Tap
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def moment (i : Nat) := 12*i+6
def site (e i : Nat) : Int := ↑e+↑(moment i)-2
def pixel (x : Row) (e i : Nat) := Rule30.run x (moment i) (site e i)
def edit (x : Row) (e i : Nat) : Row := fun j =>
  if j=site e i then !pixel x e i else Rule30.run x (moment i) j

def observed (x : Row) (e i t : Nat) :=
  if t<moment i then Rule30.run x t 0 else Rule30.run (edit x e i) (t-moment i) 0

variable {y : Tape} {n i e m t : Nat} {b : Bool}

theorem wait (h : Distance y n i) (d : drop y n=Ripple.tail) (l : t≤12*i) :
    steps y t (n+20+t)=beat 0 t := by
  let u := t/12
  have a : u≤i := by unfold u;omega
  have r := h
  rw [show i=u+(i-u) by omega] at r
  have g := cone (r.split.1.stock d Ripple.stable) (20+12*u) (t%12) (by omega)
  rw [←steps_add,show 12*u+t%12=t by unfold u;omega,
    show n+(20+12*u)+t%12=n+20+t by unfold u;omega,
    show 20+12*u=4*(5+3*u) by omega,phase,beat] at g
  rw [g,beat,show (t%12+24*(5+3*u))%30=(t+24*0)%30 by unfold u;omega]

theorem laterRead (a : 2≤n) (h : State y n m b) (l : 12*i≤t)
    (u : t≤due 5 (i+m) b) :
    steps y (t-12*i) (n+20+t)=answer 5 (i+m) b t := by
  have r := reached a h (5+3*i) (t-12*i) (by omega) (by unfold due at *;omega)
  rw [show n+4*(5+3*i)+(t-12*i)=n+20+t by omega] at r
  rw [r,answer,answer,beat,beat,show (t-12*i+24*(5+3*i))%30=(t+24*5)%30 by omega]
  simp [show t-12*i=due (5+3*i) m b ↔ t=due 5 (i+m) b by unfold due;omega]

theorem intact (x : Row) (l : (↑t:Int)<site e i) :
    observed x e i t=Rule30.run x t 0 := by
  unfold observed
  split
  · rfl
  rename_i a
  have same (s : Nat) (j : Int) (h : j+↑s<site e i) :
      Rule30.run (edit x e i) s j=Rule30.run (Rule30.run x (moment i)) s j := by
    induction s generalizing j with
    | zero => rw [Rule30.run,Rule30.run,edit,if_neg (by omega)]
    | succ s ih =>
      rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
        ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  rw [same _ _ (by omega),←Rule30.run_add,show moment i+(t-moment i)=t by omega]

theorem physicalChange (x : Row) (e i n u j : Nat) (a : 2*(moment i+u)≤j) :
    steps (changed (steps (line x (n+e)) (12*i)) n) u j=
    Rule30.run (edit x e i) u (↑(n+e:Nat)+↑(moment i+u:Nat)-↑j) := by
  induction u generalizing j with
  | zero =>
    rw [steps,changed,RingScan.replace,Rule30.run,edit,←steps_add]
    by_cases h : j=n+2
    · subst j
      rw [if_pos rfl,if_pos (by unfold site;omega),physical _ _ _ _ (by unfold moment at *;omega),
          pixel,site,moment]
      congr 2
      omega
    rw [if_neg h,if_neg (by unfold site;omega),physical _ _ _ _ (by unfold moment at *;omega)]
    rfl
  | succ u ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
    rw [Nat.add_comm 2 j,steps,push,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      Rule30.run,Rule30.step,localRule]
    congr 1
    · congr 1; omega
    · congr 1 <;> congr 1 <;> omega

end Field.Machine.Finite.Beacon.Tap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
