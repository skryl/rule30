import Rule30.CompassRingColorUpper

/-!
Compile in the other direction. Save one previous colour, feed the
letter pairs, and decide at the terminal. The explicit absorbing
reject state ignores all later colours.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak.Color
open Pulse (Word)
open Queue.Filter (Machine)

abbrev Memory (S : Type) := Option (S × Option Hue)
variable {S : Type} (step : S → Bool → S) (init : S) (flag : S → Bool)

def states (c : Count S) : Count (Memory S) := (c.pair (Count.fin 13).extra).extra
def save (k : S) (b : Nat) : Option (Memory S) := some (some (k,some (reduce b)))
def light (k : S) (b : Nat) : Option (Option Bool) → Option (Memory S)
  | none => save k b
  | some (some d) => save (step k d) b
  | some none => if flag k then none else some none

def listen : Machine (Memory S) Nat where
  start := some (init,none)
  next
    | none,_ => some none
    | some (k,none),b => save k b
    | some (k,some a),b =>
      light step flag k b (if usable ((b+13-a.val)%13) then parse a.val else none)

variable {w : Word} {t u : Nat} {k : S}
local notation "receiver" => listen step init flag
local notation "accepts" => alarm step init (fun i => flag i=true)

theorem held (w : Word) (t u : Nat) (k : S) :
    shift receiver (save k (hue (code.row w) t)) (hue (code.row w) u)=
      light step flag k (hue (code.row w) u) (emit (code.row w) t u) := by
  have a : hue (code.row w) t<13 := by
    rw [Ring.encoded,row,color]
    exact Nat.mod_lt _ (by decide)
  simp only [shift,save,listen,Option.some_bind,reduce,Nat.mod_eq_of_lt a,emit,jump]

theorem pipeline (h : Flow step init (code.row w) t k) (g : Link (code.row w) t u)
    (a : Flash receiver (code.row w) u (save k (hue (code.row w) t))) :
    observed receiver (code.row w) := by
  induction h generalizing u with
  | start => exact .step g a
  | skip _ l e ih =>
    apply ih l
    apply Flash.step g
    rw [held,e]
    exact a
  | feed _ l e ih =>
    apply ih l
    apply Flash.step g
    rw [held,e]
    exact a

theorem toRecord (a : accepts (code.row w) u) :
    observed receiver (code.row w) := by
  obtain ⟨t,k,h,g,e,z⟩ := a
  obtain ⟨_,l⟩ := later w g.last
  apply pipeline step init flag h g
  apply Flash.step l
  rw [held,e,light,if_pos z]
  exact .stop

theorem dead {x : Row} {v : Option (Memory S)} (a : Flash receiver x u v)
    (e : v=some none) : False := by
  induction a with
  | stop => contradiction
  | step _ _ ih =>
    rw [e] at ih
    exact ih rfl

theorem fromRecord {v : Option (Memory S)} (a : Flash receiver (code.row w) u v)
    (h : Flow step init (code.row w) t k) (g : Link (code.row w) t u)
    (e : v=save k (hue (code.row w) t)) :
    ∃ r, accepts (code.row w) r := by
  induction a generalizing t k with
  | stop => contradiction
  | @step u r v l f ih =>
    subst v
    have q := held step init flag w t u k
    cases z : emit (code.row w) t u with
    | none =>
      rw [z,light] at q
      exact ih (.skip h g z) l q
    | some b =>
      cases b with
      | some b =>
        rw [z,light] at q
        exact ih (.feed h g z) l q
      | none =>
        by_cases p : flag k=true
        · exact ⟨u,t,k,h,g,z,p⟩
        rw [z,light,if_neg p] at q
        exact False.elim (dead step init flag f q)

theorem listener (w : Word) :
    observed receiver (code.row w) ↔ flag (w.foldl step init)=true := by
  have a : observed receiver (code.row w) ↔ ∃ u, accepts (code.row w) u := by
    constructor
    · intro h
      cases h with
      | step g f => exact fromRecord step init flag f .start g rfl
    rintro ⟨u,g⟩
    exact toRecord step init flag g
  rw [a]
  simp only [finished]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

theorem lower {L : Word → Prop} (a : regular L) : observable L := by
  obtain ⟨T,⟨c⟩,i,f,b,h⟩ := a
  exact ⟨Memory T,⟨states c⟩,listen f i b,fun w => (listener f i b w).trans (h w)⟩

theorem classification (L : Word → Prop) : observable L ↔ regular L :=
  ⟨upper,lower⟩

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak.Color
