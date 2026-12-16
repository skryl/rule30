import Rule30.CouplerReedTrial
import Rule30.CouplerReedResult

/-! On either Flag input a diagnostic inversion at rank K+1
erases the original head parse and exchanges the reports. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)
open Copper
open Loop (Setup evolve)
open Flag (span entry roof pos medium rank header offset lag pin)
open Ruler (frame)
open DoubleTape (Returns)
open Flag (stage count strobe epoch program input produced liveLong current Reads Contains)
open Queue.Binary (parse Move age)
open Queue.Flare.Focus.Path (live)
open Pulse (Word)
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable (q : Setup) (b : Bool)

theorem flagFlip (m : 2^600∣q.w) (t : Nat) (l : t≤span q+976) :
    sees (trial (Flag.start q b) (span q) (Flag.trial q b)) t ↔
      t=span q+976 ∧ b=true := by
  have g : ∀t<span q+13, ¬report (Flag.start q b) t :=
    fun t f r => Nat.not_le_of_gt f (flagPast q b _ r)
  have h : ∀i≤0, Flag.trial q b i=run (Flag.start q b) (span q) i :=
    fun _ d => if_neg (by omega)
  have e : ∀u≤976, run (Flag.trial q b) u (-287)=run (Flag.plate q.k (!b)) u (-287) := by
    intro u r
    apply light_cone
    intro i f _
    rw [Flag.trial,Flag.switched,flagRank q b m i (by omega)]
    split
    · subst i;rw [Flag.contact,Flag.contact]
    rename_i k
    rw [Flag.same _ b _ k,Flag.same _ (!b) _ k]
  cases b
  · exact iff_of_false (trialQuiet g h e (Flag.panel _ true).1 (Flag.stays _) l) (by simp)
  have z := trialFirst g h e (Flag.goes q.k).1 (Flag.goes q.k).2 (by decide) (by decide)
  constructor
  · intro w
    exact ⟨Nat.le_antisymm l (Nat.le_of_not_gt (fun a => z.2 t a w)),rfl⟩
  rintro ⟨rfl,_⟩
  exact z.1

theorem erased (n : Nat) (k : Nat) (w : Word) :
    let y := Flag.switched (run (encoding.row (input n b)) (span (setup n)))
    ¬parse (sender n b) 18 (fun j => y (j+↑(travel n))) k (b::w)=true := by
  have e : (sender n b).E+epoch n=age (count n) (b::true::true::false::Flag.data n) :=
    Flag.rawAge n b
  have z := address n b
  dsimp only
  apply Queue.Binary.noHead e
  constructor
  · dsimp only
    rw [z,Flag.switched,if_pos rfl,(tap n b).2,installed,Flag.received]
    cases b <;> decide
  intro i l
  dsimp only
  rw [readAt,Flag.switched,if_neg (by omega)]

theorem diagnostic (n : Nat) (t : Nat) (l : t≤span (setup n)+976) :
    let x := encoding.row (input n b)
    let D := span (setup n)
    sees (trial x D (Flag.switched (run x D))) t ↔ t=D+976 ∧ b=true := by
  rw [installed]
  exact flagFlip _ _ (wide n) t l

end Rule30.Coupler.Reed
