import Rule30.TrackChimeFrostFlightParityCount

/-! The second bit detects empty. The third bit identifies
an original head before any write. After a nonempty write the
first bit identifies each live head. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {w u : Word} {n i : Nat} {b : Bool} {f : Stream}

theorem plus (g : Online.At w i u n) (k : Nat) :
    age w+(n+unitAt i*k)=2^(3*i)*(1+Snap.pack u+k) := by
  rw [←Nat.add_assoc,g,Snap.beginTime,unitAt,Nat.mul_add,
    Nat.mul_comm (1+Snap.pack u)]

theorem empty (h : Feed w f) (g : Online.At w i [] n) :
    f (n+unitAt i)=(!parity i) := by
  have a := plus g 1
  simp only [Snap.pack,Nat.mul_one] at a
  have e : age w+(n+unitAt i)=2^(3*i+1)*1 := by
    rw [a,Nat.mul_one,Nat.pow_succ]
  rw [atRank h e (by decide) (by rw [Nat.pow_succ,unitAt];omega),flip,base]

theorem live (h : Feed w f) (g : Online.At w i (b::u) n) :
    f (n+unitAt i)=parity i := by
  have a := plus g 1
  rw [Nat.mul_one,Snap.pack] at a
  have z : (1+(Snap.letter b+8*Snap.pack u)+1)%2=1 := by
    cases b <;> simp [Snap.letter] <;> omega
  rw [atRank h a z (by unfold unitAt;omega),base]

theorem late (h : Feed w f) (g : Online.At w i (b::u) n) (l : age w≤n) :
    f n=(if b then parity i else !parity i) := by
  obtain ⟨a,e,z⟩ := Online.factor g
  have p := Nat.le_mul_of_pos_right (2^(3*i+Snap.depth (b::u).head?)) (show 0<a by omega)
  rw [atRank h e z (by omega)]
  cases b <;> rw [List.head?_cons,Snap.depth]
  · rw [flip,base];rfl
  rw [show 3*i+2=3*i+1+1 by omega,flip,flip,base];simp

theorem early (h : Feed w f) (g : Online.At w i (b::u) n) (l : n≤unitAt i) :
    f (n+unitAt i+unitAt i)=(if b then !parity i else parity i) := by
  have a := plus g 2
  rw [Nat.mul_two,←Nat.add_assoc (n),Snap.pack] at a
  have p : 0<unitAt i := Nat.two_pow_pos _
  cases b
  · have d : 2^(3*i+2)∣age w+(n+unitAt i+unitAt i) := by
      rw [a,Nat.pow_add]
      refine ⟨2+2*Snap.pack u,?_⟩
      rw [Nat.mul_assoc]
      apply congrArg (fun k : Nat => 2^(3*i)*k)
      simp [Snap.letter];omega
    have e : 2^(3*i+2)=unitAt i*4 := by rw [unitAt,Nat.pow_add]
    rw [fresh h d (by omega) (by omega),show 3*i+2=3*i+1+1 by omega,flip,flip,base]
    simp
  have d : age w+(n+unitAt i+unitAt i)=2^(3*i+1)*(3+4*Snap.pack u) := by
    rw [a,Nat.pow_add,Nat.mul_assoc]
    apply congrArg (fun k : Nat => 2^(3*i)*k)
    simp [Snap.letter];omega
  rw [atRank h d (by omega) (by rw [Nat.pow_succ,unitAt];omega),flip,base];rfl

end Rule30.TrackChime.Frost.Flight.Parity
