import Rule30.CompassBellApertureSevenSoundPortDuoRun

/-!
Erasing a contact on a copy removes the corresponding parse at
every address. These lemmas concern genuine Queue readings. The
physical effect on the fixed station is proved separately.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
open Rotor.Front.Pair.Compass
open Queue Tower.Sentry
open Fast (Clock precision)
open Pulse (Word)

variable {c : Clock} {j n : Nat} {x : Row}

theorem noEmpty (e : c.E+n=Queue.launch j [])
    (q : Rightmost x (c.row n) (c.tap (j+2))) (k : Nat) :
    c.parse x k []=false := by
  apply Bool.eq_false_iff.mpr
  intro p
  have a := ForwardLoom.Glass.address e p (fun r l=>q.2 _ (Int.lt_trans (c.decrease (j+1)) l))
  subst k
  have f := (c.parsed e ..).mpr ⟨rfl,rfl⟩
  have o : c.tap (j+2)≤c.d := by unfold Clock.tap;omega
  have r : c.tap (precision j [])<c.tap (j+2) := c.decrease (j+2)
  exact q.1 (((c.band ..).mp p _ r o).trans ((c.band ..).mp f _ r o).symm)

theorem noHead {u : Word} {b : Bool} (e : c.E+n=Queue.launch j (b::u))
    (q : Rightmost x (c.row n) (c.tap (j+1))) (k : Nat) (v : Word) :
    c.parse x k (b::v)=false := by
  apply Bool.eq_false_iff.mpr
  intro p
  have a := ForwardLoom.Glass.address e p q.2
  subst k
  let m := c.offset (Queue.launch j (b::v)) (precision j (b::v))
  have l : j+2≤precision j (b::v) := by unfold precision;omega
  have same : (c.E+n)%2^(j+2)=Queue.launch j (b::v)%2^(j+2) := by
    rw [e,formula,formula,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
      Queue.body,Queue.body]
    congr 1
    omega
  have t : (c.E+m)%2^(j+2)=Queue.launch j (b::v)%2^(j+2) := by
    unfold m
    rw [c.offset_age]
    obtain ⟨d,g⟩ := Nat.pow_dvd_pow 2 l
    rw [g,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have f := (c.test ..).mpr same
  have g := (c.test ..).mpr t
  have o : c.tap (j+1)≤c.d := by unfold Clock.tap;omega
  have z := ((c.band ..).mp f _ (c.decrease (j+1)) o).trans
    ((c.band ..).mp g _ (c.decrease (j+1)) o).symm
  exact q.1 (((c.band ..).mp p _ (c.decreasing (by omega)) o).trans z.symm)

theorem eraseTerminal (a : Bool) :
    let c := clock a false
    let z := Canal.Fork.viewed c (rank a) (time a) 0
    Rightmost z (c.row (strobe a)) (c.tap (rank a)) ∧
    (∀k,c.parse z k []=false) := by
  intro c z
  have q : Rightmost z (c.row (strobe a)) (c.tap (rank a)) :=
    Canal.Fork.contrast (r:=rank a) (t:=time a) (d:=0) rfl
  exact ⟨q,noEmpty (endLaunch a) q⟩

theorem eraseChild :
    let c := clock true false
    let z := Canal.Fork.viewed c 4 66 0
    Rightmost z (c.row 33) (c.tap 4) ∧
    (∀k v,c.parse z k (false::v)=false) := by
  intro c z
  have q : Rightmost z (c.row 33) (c.tap 4) :=
    Canal.Fork.contrast (r:=4) (t:=66) (d:=0) rfl
  exact ⟨q,noHead (j:=3) (u:=[]) rfl q⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
