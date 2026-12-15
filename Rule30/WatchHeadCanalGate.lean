import Rule30.WatchHeadCanalKey

/-! At the real penultimate phase-zero row of the generated
packet launch, site four is an independent switch. The same
switch law holds for every continuation beyond site nineteen. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

private def prepared : Stage := ⟨13,0x5f4,[32]⟩

private def lead : List Stage :=
  [⟨13,0xc16,[48]⟩,
   ⟨13,0x1632,[24]⟩,
   ⟨13,0x135e,[13,45]⟩,
   ⟨13,0x1d43,[20,36,52]⟩,
   ⟨13,0x564,[23,55,63]⟩,
   ⟨13,0x1d3e,[1,17,49]⟩,
   ⟨13,0x5c2,[2,26,34,58]⟩,
   ⟨13,0xc66,[7,11,39,43,55]⟩,
   ⟨13,0x6ba,[9,17,25,41,57]⟩,
   ⟨13,0x1a8a,[15,27,31,47,59,63]⟩,
   ⟨13,0xadb,[0,8,16,32,40,48]⟩]

private theorem ok : check 0 prepared lead=true := by decide +kernel

def key (v : Bool) := if v then 0x405fc else 0x405f4

variable {x : Row} {b : Int}

theorem launchKey (h : Lower x b 0) (u : Has x (b+1) 19 (key false)) (n : Nat) :
    First x (b-41*↑n) (11+129*n) ∧ Pulse (run x (11+129*n)) (b-41*↑n) := by
  have a := verified h (show prepared.holds x b from ⟨32,by decide,u⟩) ok
  exact deliver a.1 ⟨a.1.2.phase (by decide),a.2⟩ n

theorem lockKey (h : Lower x b 0) (u : Has x (b+1) 19 (key true)) : Off x b := by
  apply Locked.forever (t:=0)
  exact ⟨h,1532,by decide,u.replace (by decide) (by decide)⟩

theorem keyBit (h : Lower x b 0) (u : Has x (b+1) 19 (key false)) (v : Bool) :
    Lower (trial x (b+4) v) b 0 ∧ Has (trial x (b+4) v) (b+1) 19 (key v) := by
  constructor
  · intro i
    rw [trial,if_neg (by omega),h]
  intro i hi
  by_cases e : i=3
  · rw [trial,if_pos (by omega),e]
    cases v <;> decide
  rw [trial,if_neg (by omega),←u i hi]
  have a : ∀ w : Bool, ∀ i : Fin 19, i.val≠3 →
      (key w).testBit i.val=(key false).testBit i.val := by decide +kernel
  exact a v ⟨i,hi⟩ e

def port (n : Nat) := run (board n [true]) 1131

private def low (t z : Nat) := (t%13==0) && (z%2^19==key false)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem found : inspect low 1131 0 (fuel [true])=true := by decide +kernel

theorem present (n : Nat) : Lower (port n) (site n) 0 ∧
    Has (port n) (site n+1) 19 (key false) := by
  obtain ⟨a,y,e,r⟩ := inspected found (site n)
  rw [low,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at e
  refine ⟨a.2.phase e.1,?_⟩
  intro i hi
  rw [port,board,r,upper,←e.2,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem pin (n : Nat) (v : Bool) :
    Watched.alarm.eventually (trial (port n) (site n+4) v) ↔ v=false := by
  obtain ⟨a,q⟩ := keyBit (present n).1 (present n).2 v
  cases v
  · exact ⟨fun _ => rfl,fun _ => ⟨_,(fires (launchKey a q n).1).1⟩⟩
  exact ⟨fun f => False.elim (absent (lockKey a q) f),
    fun f => False.elim (Bool.false_ne_true f.symm)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
