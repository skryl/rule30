import Rule30.QueueDialCursorOrder

/-! Following the western member of the pair to its first return deletes the observed symbol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
local notation "unitClock" => Portico.unit
variable (q : Clock) (z : q.P=1) (j : Nat) (b : Bool) (w : Word)
include z

theorem observed (t : Nat) (i : Int) (c : Bool) :
    read q.d (q.tap j) (q.row (release (j+1) (b::w))) q.x t i c ↔
      t=2^(j+1)*6 ∧ i=q.tap (j+3) ∧ c=b := by
  let a := release (j+1) (b::w)
  let h := 2^(j+1)
  have l : h∣a := Nat.dvd_mul_right _ _
  have r : h∣a+h*4 := Nat.dvd_add l (Nat.dvd_mul_right _ _)
  have e : h*4+h*2=h*6 := by omega
  constructor
  · rintro ⟨u,v,f,g,d,rfl⟩
    have y := (pulses q z j _ _ _ l).mp f
    rw [y,Gong.relative q z] at g
    have p := (pulses q z j _ _ _ r).mp g
    rw [y,p,show 2^(j+1)*4+2^(j+1)*2=2^(j+1)*6 from e,
      Gong.relative q z,Gong.relative q z] at d
    exact ⟨by rw [y,p];exact e,(ordered q j w b c i).mp d⟩
  rintro ⟨rfl,rfl,rfl⟩
  refine ⟨h*4,h*2,(pulses q z j _ _ _ l).mpr rfl,?_,?_,e.symm⟩
  · rw [Gong.relative q z];exact (pulses q z j _ _ _ r).mpr rfl
  rw [e,Gong.relative q z,Gong.relative q z]
  exact (ordered q j w _ ..).mpr ⟨rfl,rfl⟩

omit z in
theorem spare :
    release (j+1) (b::w)+2^(j+1)*6<release (j+4) w := by
  have e : release (j+1) (b::w)+2^(j+1)*(10-2*b.toNat)=release (j+4) w := by
    rw [release,release,body,show j+4=j+1+3 by omega,Nat.pow_add _ (j+1) 3,
      show 2^3=8 from rfl,Nat.mul_assoc,←Nat.mul_add]
    congr 1;cases b <;> simp <;> omega
  rw [←e]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by cases b <;> decide) (Nat.two_pow_pos _)) _

theorem deleted (t : Nat) (i : Int) (c : Bool) :
    pop q.d (q.tap j) (q.row (release (j+1) (b::w))) q.x t i c ↔
      release (j+1) (b::w)+t=release (j+4) w ∧ i=q.tap (j+3) ∧ c=b := by
  let a := release (j+1) (b::w)
  let u := 2^(j+1)*6
  let v := release (j+4) w-(a+u)
  have e : a+u<release (j+4) w := spare j b w
  have x : a+u+v=release (j+4) w := by unfold v;omega
  have l : v≤2^(j+4) := by
    have g : a+2^(j+1)*(10-2*b.toNat)=release (j+4) w := by
      unfold a
      rw [release,release,body,show j+4=j+1+3 by omega,Nat.pow_add _ (j+1) 3,
        show 2^3=8 from rfl,Nat.mul_assoc,←Nat.mul_add]
      congr 1;cases b <;> simp <;> omega
    rw [show j+4=j+1+3 by omega,Nat.pow_add _ (j+1) 3,show 2^3=8 from rfl]
    have s := Nat.mul_le_mul_left (2^(j+1)) (show 10-2*b.toNat≤10 by omega)
    unfold u at *;omega
  have y : first q.d (q.tap (j+3)) (q.row (a+u)) q.x v :=
    (template q z ..).mpr ⟨by omega,l,by rw [x];exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show j+3+1≤j+1+4 by omega)) (Gong.returns (j+1) w)⟩
  constructor
  · rintro ⟨d,s,r,f,rfl⟩
    obtain ⟨f₀,rfl,rfl⟩ := (observed q z j _ w ..).mp r
    rw [f₀,Gong.relative q z] at f
    have t' : s=v := by
      rcases Nat.lt_trichotomy s v with p|p|p
      · exact False.elim (y.2.2 _ f.1 p f.2.1)
      · exact p
      exact False.elim (f.2.2 _ y.1 p y.2.1)
    rw [f₀,t',←Nat.add_assoc];exact ⟨x,rfl,rfl⟩
  rintro ⟨h,rfl,rfl⟩
  change a+t=release (j+4) w at h
  exact ⟨u,v,(observed q z j _ w ..).mpr ⟨rfl,rfl,rfl⟩,by rw [Gong.relative q z];exact y,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
