import Rule30.FlareMountSafe

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

open Prefix (alarm)

variable {p : Program} {w : Word} {j : Nat}

theorem proxySound (p : Program) : Sound p (proxy p) := by
  intro w z
  obtain ⟨j,l,b⟩ := alignedSound (alignedProxy p) w z
  rw [←(agrees z j).1] at b
  exact ⟨j,l,b⟩

theorem verdict (p : Program) (w : Word) :
    persistent (proxy p) w=false ↔ Halts next halted (initial p w) ∧ Clean p w := by
  constructor
  · intro z
    obtain ⟨j,_,b⟩ := proxySound p w z
    exact ⟨⟨j,b⟩,fun i => secure (agrees z i).2⟩
  rintro ⟨⟨j,b⟩,g⟩
  apply (classification (alignedProxy p) w).mp
  refine ⟨j,?_⟩
  change halted (tapeAt (proxy p) w j)
  rw [←cleanAgrees g];exact b

def patched (p : Program) := code p (proxy p)

theorem signal (p : Program) (w : Word) :
    (∃ t,Mill.double (Mill.trace ((patched p).row w) 2) t) ↔
      Halts next halted (initial p w) ∧ Clean p w := by
  rw [patched,pairIff p w (alignedProxy p),classification (alignedProxy p),verdict]

theorem spatial (p : Program) (w : Word) :
    alarm.eventually ((patched p).row w) ↔
      Halts next halted (initial p w) ∧ Clean p w := by
  rw [patched,encoded,←verdict]
  cases z : persistent (proxy p) w
  · exact iff_of_true ⟨_,(lamp p z).1⟩ rfl
  exact iff_of_false (fun ⟨_,f⟩ => (hush p z).2 ⟨_,(Prefix.fires _).mp f⟩) (by decide)

theorem every (h : visit p w j) :
    Track (proxy p) w j (tapeAt p w j) (run ((patched p).row w) (time p w j)) ∧
    ∀ t≤time p w j, ¬Mill.double (Mill.trace ((patched p).row w) 2) t ∧
      ¬alarm.fires (run ((patched p).row w) t) :=
  ⟨track _ h,fun _ l => during (proxySound p) h l⟩

theorem bypass (b : ¬Safe (tapeAt p w j)) :
    Mill.Socket.Quiet (Mill.trace ((patched p).row w) 2) ∧ ¬alarm.eventually ((patched p).row w) := by
  have z : persistent (proxy p) w=true := by
    cases e : persistent (proxy p) w
    · exact False.elim (b (((verdict p w).mp e).2 j))
    rfl
  exact ⟨by rw [patched,encoded];exact (hush p z).1,
    fun h => b (((spatial p w).mp h).2 j)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
