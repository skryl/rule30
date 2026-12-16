import Rule30.PentaTollEyeProgram

/-! One common finite western encoding, with no need even
to specify the initial eastern extension for these laws. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

def eyeCode := Eye.code u.eyeProgram 0 (u.D*u.c.size) 0 (fun _ => 0)
def western := u.eyeCode.row []
def fits (x : Row) := ∀i : Int,i<8 → x i=u.western i

theorem eyeBuilt : u.western=Eye.row u.eyeProgram 0 := by
  let x := Eye.row u.eyeProgram 0
  let w := u.contacts x
  have g : Eye.Law (Eye.row u.eyeProgram (Eye.data u.eyeProgram (u.vals w) 0))
      u.eyeProgram (u.vals w) := by
    rw [show Eye.data u.eyeProgram (u.vals w) 0=0 from u.eyeZero x]
    exact u.eyeLaw x
  have e := u.eyePeriod.built g (fun _ => 0) []
  rw [show Eye.data u.eyeProgram (u.vals w) 0=0 from u.eyeZero x] at e
  exact e

theorem eyeReady {x : Row} (h : u.fits x) :
    Eye.Ready x u.eyeProgram 0 (Eye.data u.eyeProgram (u.vals (u.contacts x)) 0) := by
  have a := Eye.seed u.eyeProgram 0
  rw [u.eyeZero]
  constructor
  · intro i l
    rw [h i (by omega),u.eyeBuilt]
    exact a.base i l
  intro i l
  rw [h _ (by omega),u.eyeBuilt]
  exact a.data i l

theorem eyeWatch {x : Row} (h : u.fits x) :
    Eye.Watch x (Eye.sent u.eyeProgram (u.vals (u.contacts x))) :=
  (u.eyeReady h).watch (u.eyeLaw x)

theorem eyeLamp {x : Row} (h : u.fits x) (k : Nat) :
    Eye.lamp x k=answer u.cards (u.vals (u.contacts x)) k :=
  ((u.eyeReady h).read (u.eyeLaw x) k).2

theorem eyeEcho {x : Row} (h : u.fits x) (j r : Nat) (l : r<u.D) :
    run x (period*(u.D*j+r)+8) (-1)=(u.contacts x j && u.test j r (u.acc (u.contacts x) j)) :=
  (u.eyeLamp h _).trans (u.answerAt _ _ _ l)

theorem contactTime {x : Row} (j : Nat) (g : 0<j) :
    u.contacts x j=run x (period*(u.D*j)-344) 220 := by
  rw [contacts,if_neg (by omega),Eye.bit]
  have := Nat.mul_pos u.pos g
  rw [show period*(u.D*j-1)+69193=period*(u.D*j)-344 by unfold period;omega]

theorem eyeHeld {x : Row} (h : u.fits x) (j : Nat) :
    Five.Held (run x (period*(u.D*j))) (Eye.supply u.eyeProgram (u.D*j))
      (Eye.state (u.acc (u.contacts x) j) (u.contacts x j)) := by
  have a := ((u.eyeReady h).advance (u.eyeLaw x) (u.D*j)).1
  have b := u.dataEye (u.contacts x) j 0 u.pos
  rw [Nat.add_zero] at b
  rw [b] at a
  exact a

theorem eyeBudget :
    (u.eyeCode.data []).length+u.eyeCode.left.bits.length≤
      69537*(u.D*u.c.size)+8+2^(139074*(u.D*u.c.size)) := by
  have a := Eye.budget u.eyeProgram 0 (u.D*u.c.size) 0 (fun _ => 0) []
  simp only [Nat.zero_add] at a
  exact a

end Rule30.Penta.Toll.Station.Driver
