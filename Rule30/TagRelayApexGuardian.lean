import Rule30.TagRelayApexGuardianLand
import Rule30.TagRelayApexLossBlank
import Rule30.TagRelayApexSirenRead

/-! A landing that treats both phases five and six as the same flag
for the next visit. Phase six is reserved for the physically blanked
packet. Every other live Siren state has a separate physical code. -/
namespace Rule30.TagRelay.Apex.Guardian
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Siren (labels position)
open Rule30.Packet (Has)
open Fir (view)
set_option maxHeartbeats 2400000

def spins := 5
def visit := 17122
def program : Stream.Program := fun _ => Land.finish.command spins
def tape := Stream.tape program 0

def code (i : Nibble) : Nibble := [9,9,9,11,8,5,3,9,9,9,9,9,1,14,9,12][i.val]!
def Prepared (x : Row) (i : Nibble) := Ready x tape (code i)

inductive Mode where
  | pass
  | nick
  | blank
  deriving DecidableEq

def clear (a : Mode) (x : Row) : Row := fun j =>
  if (a≠.pass ∧ j= -876) ∨ (a=.blank ∧ j= -875) then false else x j

/-- Physical label at the incoming message. A total loss is observable
as the alternate label six even though the stationary column is quiet. -/
def arriving (i : Nibble) (a : Mode) : Nibble :=
  if i=5 ∧ a=.blank then 6 else code i

def move (j : Nibble) := phase (Land.arrive j) spins

variable {x : Row} {i : Nibble}

theorem codes (i : Nibble) (a : Mode) (u : i∈labels) :
    (code i=5 ↔ i=5) ∧ code i≠6 ∧
    move (arriving i a)=code (Siren.move i) := by
  cases a <;> decide +revert +kernel

theorem repeats (n : Nat) : Echo.Repeats program n := fun _ => rfl

theorem encoding :
    ∃e : Encoding,∀i : Nibble,i∈Siren.Source.seeds →
      Prepared (e.row (Siren.Source.input i)) i := by
  obtain ⟨a,h⟩ := (repeats 1).encoding (by decide) (fun w => code (Siren.choose w))
  refine ⟨a,fun i q => ?_⟩
  have g := h (Siren.Source.input i)
  have b : ∀j : Nibble,j∈Siren.Source.seeds → Siren.choose (Siren.Source.input j)=j :=
    by decide +kernel
  rwa [b _ q] at g

theorem launch (g : Prepared x i) :
    Ready x (Land.finish.issue spins tape) (code i) := by
  have h := Stream.installed program 0
  rw [(repeats (0+1)).tape] at h
  exact ⟨g.base.trans h,g.word⟩

theorem nick (x : Row) : clear .nick (run x 2066)=Loss.erase x := by
  funext j
  simp [clear,Loss.erase]

theorem blank (x : Row) : clear .blank (run x 2066)=Loss.Blank.erase x := by
  funext j
  simp [clear,Loss.Blank.erase,Loss.erase]
  exact (show ∀u v z : Bool, (u && v && z)=(v && (u && z)) by decide) _ _ _

theorem unchanged (g : Prepared x i) (a : Mode) (p : code i≠5) :
    clear a (run x 2066)=run x 2066 := by
  have z := launch g
  cases a
  · funext j;simp [clear]
  · rw [nick]
    exact Loss.unchanged (r:=reader) (y:=Land.supply (carry spins tape)) z (far spins) p
  rw [blank]
  exact Loss.Blank.unchanged (r:=reader) (y:=Land.supply (carry spins tape)) z (far spins) p

theorem returned (g : Prepared x i) (u : i∈labels) (a : Mode) :
    Prepared (run (clear a (run x 2066)) 15056) (Siren.move i) := by
  have z := launch g
  have c := codes i a u
  rw [Prepared,←c.2.2]
  by_cases p : i=5
  · subst i
    cases a
    · rw [show clear .pass=fun x => x by funext x j;simp [clear],←run_add]
      exact Land.finish.returned (k:=spins) (y:=tape) z
    · rw [nick]
      exact Loss.returned Land.finish (k:=spins) (y:=tape) z
    rw [blank]
    exact Loss.Blank.returned Land.finish (k:=spins) (y:=tape) z
  rw [unchanged g a (fun h => p (c.1.mp h)),←run_add,arriving,if_neg (by simp [p])]
  exact Land.finish.returned (k:=spins) (y:=tape) z

theorem message (g : Prepared x i) (u : i∈labels) (a : Mode) :
    Has (view (run (clear a (run x 2066)) 14716) 144) 0 38 (Apex.message (arriving i a)) := by
  have z := launch g
  have c := codes i a u
  by_cases p : i=5
  · subst i
    cases a
    · rw [show clear .pass=fun x => x by funext x j;simp [clear],←run_add]
      exact (message_at (y:=Land.supply (carry spins tape)) z (far spins)).2
    · rw [nick]
      exact (Loss.message_at (y:=Land.supply (carry spins tape)) z (far spins)).2
    rw [blank]
    exact (Loss.Blank.message_at (y:=Land.supply (carry spins tape)) z (far spins)).2
  rw [unchanged g a (fun h => p (c.1.mp h)),←run_add,arriving,if_neg (by simp [p])]
  exact (message_at (y:=Land.supply (carry spins tape)) z (far spins)).2

end Rule30.TagRelay.Apex.Guardian
