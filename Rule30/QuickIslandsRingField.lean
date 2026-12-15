import Rule30.QuickIslandsRingTrace

/-! A common periodic drive stores the branch forever. The
initial row incorporates the entire prelude and the repeating
drive to its west. -/
namespace Rule30.Quick.Islands.Ring
open Decade (Rail Pair pull pairs push rewind)

def turn (w : Nat) := ((w >>> 1) &&& 65535) ||| ((w &&& 1) <<< 16)
def inverse (p : Nat × Nat) := (turn p.1 ^^^ (p.1 ||| p.2),p.1)

def column : Nat → Nat × Nat
  | 0 => (0x15fe,0x1e001)
  | i+1 => inverse (column i)

def field (t i : Nat) : Pair :=
  ((column i).1.testBit (t%17),(column i).2.testBit (t%17))

def ground (t : Nat) : Rail := fun i => (field t i).1

private theorem bit (w t : Nat) :
    (turn w).testBit (t%17)=w.testBit ((t+1)%17) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and]
  rw [show 65535=2^16-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%17<16
  · simp [h,show ¬16≤t%17 by omega,show 1+t%17=(t+1)%17 by omega]
  simp [show t%17=16 by omega,show (t+1)%17=0 by omega]

theorem backward (t i : Nat) :
    field t (i+1)=push (ground (t+1) i) (field t i) := by
  simp only [field,column,inverse,Nat.testBit_xor,Nat.testBit_or,bit,
    ground,push,localRule]

theorem restore (t : Nat) : pull (ground (t+1)) (period t)=ground t := by
  have m (i : Nat) : pairs (ground (t+1)) (period t) i=field t i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pairs,backward,ih]
  funext i
  exact congrArg Prod.fst (m i)

def atTime (t : Nat) :=
  if t<23 then rewind (ground 1) drive t (23-t) else ground (t-22)

def terminal := atTime 0

theorem follows (t : Nat) : pull (atTime (t+1)) (drive t)=atTime t := by
  by_cases l : t<23
  · by_cases e : t=22
    · subst t
      rfl
    rw [atTime,atTime,if_pos (by omega),if_pos l,
      show 23-t=23-(t+1)+1 by omega,rewind]
  rw [atTime,atTime,if_neg (by omega),if_neg l,drive,if_neg l,
    show t+1-22=t-22+1 by omega,restore]

theorem evolve {v : Bool} {x : Nat} (h : Seven.Mixer.Good v x) (t : Nat) :
    run (Decade.packed terminal x) t=Decade.packed (atTime t) (Decade.word x drive t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,←follows t,Decade.one _ _ _ (accepts h t),Decade.word]

variable {v : Bool} {y : Row}

theorem pins (h : State terminal v y) (t : Nat) :
    run y t 0=(drive t).1 ∧
      ∀ i<5,run y t (1+↑(i:Nat))=(trace v i).testBit (offset t) := by
  obtain ⟨x,g,rfl⟩ := h
  rw [evolve g]
  constructor
  · rw [show (0:Int)= -↑(0:Nat) by decide,Decade.west,←follows t];rfl
  intro i l
  rw [Decade.east,read g t i l]

theorem blink (h : State terminal v y) (t : Nat) :
    watch.fires (run y t) ↔ v=true ∧ signal t := by
  obtain ⟨x,g,rfl⟩ := h
  rw [evolve g,watch,Seven.Mixer.fires]
  exact pattern g t

end Rule30.Quick.Islands.Ring
