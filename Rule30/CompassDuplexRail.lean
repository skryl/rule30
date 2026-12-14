import Rule30.CompassFourTerminal

/-!
A periodic right exterior. Ray 8 borders the data. At phase zero
it is the first cell of a seven-zero run in the undisturbed rail.
The clock in the right-moving frame takes 310 ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex
open Ruler
open Four (sweep)
open Four.Signed (base stable)
open Quick.Decade (field column)

def sky (t : Nat) : Row := fun j => Quick.Decade.ground (t+6) ((31-j)%155).toNat
def rail (t : Nat) : Row := fun j => sky t (j+t)

private theorem reduce (n : Nat) : column n=column (n%155) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<155
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨k,rfl⟩ : ∃ k, n=k+155 := ⟨n-155,by omega⟩
    rw [Quick.Decade.periodic,ih k (by omega),show (k+155)%155=k%155 by omega]

private theorem represent (t : Nat) (j k : Int) (lo : k<0)
    (eq : (-1-k)%155=(31-j)%155) : run base (t+6) k=sky t j := by
  have g := stable (t+6) (-1-k).toNat
  rw [show (-1:Int)-↑(-1-k).toNat=k by omega] at g
  rw [g,sky,Quick.Decade.ground,Quick.Decade.ground,field,field,reduce (-1-k).toNat,
    show (-1-k).toNat%155=((31-j)%155).toNat by omega]

theorem sky.step (t : Nat) : Rule30.step (sky t)=sky (t+1) := by
  funext j
  let k := -156-(31-j)%155
  have h : k< -1 := by unfold k;omega
  rw [Rule30.step,← represent t (j-1) (k-1) (by omega) (by unfold k;omega),
    ← represent t j k (by omega) (by unfold k;omega),
    ← represent t (j+1) (k+1) (by omega) (by unfold k;omega),
    ← represent (t+1) j k (by omega) (by unfold k;omega),show t+1+6=t+6+1 by omega]
  rfl

theorem sky.run (t : Nat) : Rule30.run (sky 0) t=sky t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Rule30.run,ih,sky.step]

theorem rail.start : rail 0=sky 0 := by funext j; simp [rail]

theorem rail.evolve (t : Nat) : frame (rail 0) t=rail t := by
  funext j
  rw [frame,rail.start,sky.run]
  rfl

theorem rail.period (t : Nat) : rail (t+310)=rail t := by
  funext j
  simp only [rail,sky,Quick.Decade.ground,field,show (t+310+6)%10=(t+6)%10 by omega,
    show (31-(j+↑(t+310:Nat)))%155=(31-(j+t))%155 by omega]

theorem rail.space (t : Nat) (j : Int) : rail t (j+155)=rail t j := by
  rw [rail,rail,sky,sky,show (31-(j+155+t))%155=(31-(j+t))%155 by omega]

theorem rail.step (t : Nat) : frame (rail t) 1=rail (t+1) := by
  rw [← rail.evolve t,← add,rail.evolve]

def East (x : Row) (t : Nat) := ∀ j>8, x j=rail t j

theorem East.after {x : Row} {s : Nat} (h : East x s) (t : Nat) :
    East (frame x t) (s+t) := by
  intro j hj
  rw [← rail.evolve,add,rail.evolve]
  exact same (a:=9) (fun _ k => h _ (by omega)) _ _ (by omega)

theorem East.round {x : Row} (h : East x 0) : East (frame x 310) 0 := by
  have a := h.after 310
  unfold East at a
  rw [rail.period] at a
  exact a

/-- Only the finite cone containing n outputs enters the packed
verification. Both exteriors beyond this cone are arbitrary. -/
theorem clip {x : Row} {j : Int} {w : Nat} (t n : Nat)
    (h : ∀ k : Nat, k<n+2*t → x (j+k)=w.testBit k) :
    ∀ k : Nat, k<n → frame x t (j+k)=(sweep 1 w t).testBit k := by
  induction t generalizing x w with
  | zero =>
    rw [origin,sweep]
    exact h
  | succ t ih =>
    rw [sweep,Nat.add_comm t 1,add]
    apply ih
    intro k hk
    rw [tick,show j+↑k+1=j+↑(k+1:Nat) by omega,
      show j+↑k+2=j+↑(k+2:Nat) by omega,h _ (by omega),h _ (by omega),h _ (by omega)]
    simpa [Plan.Packed.bit,localRule] using (Plan.Packed.update_bit (L:=1) (i:=k) (j:=0) w).symm

def stream : Nat :=
  0x59c6bf62e75587a69eaefb146d6e3d257bead80b38d7ec5ceab0f4d3d5df628dadc7a4af7d5b01671afd8b9d561e9a7abbec51b5b8f495efab602ce35fb173aac3d34f577d8a36b71e92bdf56c0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem stream.bit (k : Nat) (h : k<620) :
    stream.testBit k=rail 0 (9+k) := by
  have e : ∀ i : Fin 620, stream.testBit i.val=rail 0 (9+i.val) := by decide +kernel
  exact e ⟨k,h⟩

end Rule30.Rotor.Front.Pair.Compass.Duplex
