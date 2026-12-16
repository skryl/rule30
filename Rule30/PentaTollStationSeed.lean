import Rule30.PentaTollStationReady
import Rule30.PentaTollPeriod

/-! Only the control table and the initial finite string are
used for construction. In particular we can prove periodicity
using a witness trajectory with the return line disconnected. -/
namespace Rule30.Penta.Toll.Station.Driver
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

theorem ordinary : Runs (prog u.cards) 0 (data u.cards (u.vals u.initial)) := by
  intro k
  rw [Nat.zero_add,←u.next]
  apply Card.ordinary
  obtain ⟨j,h,rfl,l⟩ := u.splitTurn k
  rw [u.cardsAt _ _ l,u.valsAt _ _ _ l]
  exact u.busy _ _ _

theorem phaseMode (j h : Nat) : u.mode (j+u.c.size) h=u.mode j h := by
  simp only [mode,test,alert,label,Pitch.phaseLetter]

theorem phaseDest (j h : Nat) : u.dest (j+u.c.size) h=u.dest j h := by
  funext p
  simp only [dest,control,label,Pitch.phaseLetter,u.phaseMode]

theorem phaseCard (j h : Nat) (q : u.N≤j) : u.card (j+u.c.size) h=u.card j h := by
  rw [card,card,u.phaseMode,u.phaseDest,u.blank j q,u.blank (j+u.c.size) (by omega)]

theorem repeated : Repeats (prog u.cards) (u.D*u.N) (u.D*u.c.size) := by
  have q := u.c.large
  refine ⟨Nat.mul_pos u.pos (by omega),?_⟩
  intro k a
  obtain ⟨j,h,rfl,l⟩ := u.splitTurn k
  have e : u.N≤j := by
    apply Nat.le_of_not_gt
    intro b
    have w := Nat.mul_le_mul_left u.D (show j+1≤u.N from b)
    rw [Nat.mul_succ] at w
    omega
  rw [prog,prog,show u.D*j+h+u.D*u.c.size=u.D*(j+u.c.size)+h by rw [Nat.mul_add];omega,
    u.cardsAt _ _ l,u.cardsAt _ _ l,u.phaseCard _ _ e]

def encoding := Toll.code (prog u.cards) (u.D*u.N) (u.D*u.c.size) 0 (fun _ => 0)
def install := u.encoding.row []
def film := u.line.movie u.install

theorem built : u.install=Toll.row (prog u.cards) 0 := by
  have e := u.repeated.built u.ordinary (fun _ => 0) []
  rw [u.zero] at e
  exact e

theorem ready : Ready u.install (prog u.cards) 0 (data u.cards (u.vals u.physical) 0) := by
  rw [u.built,u.zero]
  exact Toll.seed _ _

theorem budget :
    (u.encoding.data []).length+u.encoding.left.bits.length≤
      69537*(u.D*u.N+u.D*u.c.size)+8+2^(139074*(u.D*u.N+u.D*u.c.size)) :=
  Toll.budget ..

end Rule30.Penta.Toll.Station.Driver
