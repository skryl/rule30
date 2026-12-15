import Rule30.CompassGrowthCounterRaceInterlockEcho

/-!
Each next installed contact is separated by fourteen times
the next raw numeral prefix, plus 39. No residues, branches,
accumulated sums or adjusted register amounts enter this list.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
open Stop (detector)

def jump (n q : Nat) := n+14*q+39

def probes (n q : Nat) : List Nat :=
  if h : q=0 then [n] else n::probes (jump n q) (q/13)
termination_by q
decreasing_by omega

def plan (y : Nat) := probes (2+y) (y/13)
def rest (m y : Nat) :=
  if y/13=0 then [] else probes (jump (m+y) (y/13)) (y/13/13)

def overflow (s r : Fin 13) := 13≤s.val+r.val
instance (s r : Fin 13) : Decidable (overflow s r) := by unfold overflow;infer_instance

def adjust (s : Fin 13) (q : Nat) :=
  if overflow s (phase q) then q-(13-s.val) else q+s.val
def rebuild (y : Nat) := adjust (phase y) (y/13)
def delay (s r : Fin 13) := if overflow s r then 26 else 13
def origin (m y : Nat) := lastX m y + delay (phase y) (phase (y/13))

variable {m y s p n q : Nat}

theorem next_low (y : Nat) :
    phase (rebuild y)=phase (y%13+y/13) := by
  apply Fin.ext
  dsimp [phase,rebuild,adjust,overflow]
  split <;> omega

theorem next_high (y : Nat) : rebuild y/13=y/13/13 := by
  dsimp [rebuild,adjust,overflow,phase]
  split <;> omega

theorem advance (m y : Nat) :
    origin m y+rebuild y=jump (m+y) (y/13) := by
  dsimp [origin,rebuild,lastX,refill,adjust,delay,overflow,phase,jump]
  split <;> omega

theorem gap_eq (m y : Nat) :
    origin m y+14*(rebuild y%13)=m+y+13*rebuild y+39+14*(y/13%13) := by
  dsimp [origin,rebuild,lastX,refill,adjust,delay,overflow,phase]
  split <;> omega

theorem opened (a : alignment m) (p y : Nat) :
    openAt p (finish p (m+y)) (origin m y) := by
  unfold alignment at a
  dsimp [origin,delay,openAt,alignment,finish,visit,lastX,refill]
  split <;> constructor <;> omega

theorem unfold_probes (m y : Nat) : probes (m+y) (y/13)=(m+y)::rest m y := by
  rw [probes,rest];split <;> rfl

theorem tail (b : 0<y/13) (m : Nat) :
    rest m y=probes (origin m y+rebuild y) (rebuild y/13) := by
  rw [rest,if_neg (by omega),advance,next_high]

theorem spaced (h : s+45≤visit p n) (q : Nat) : Spaced p s (probes n q) := by
  induction q using Nat.strongRecOn generalizing s n with
  | ind q ih =>
    rw [probes]
    split
    · exact ⟨h,True.intro⟩
    exact ⟨h,ih (q/13) (by omega) (by unfold finish visit jump;omega)⟩

theorem planned (p y : Nat) : Spaced p (meet p) (plan y) :=
  spaced (first_ok (begin_at p) y) _

def Hot (n q : Nat) : Prop :=
  if h : q=0 then send (phase n)=true else send (phase n)=true ∨ Hot (jump n q) (q/13)
termination_by q
decreasing_by omega

theorem labels (n q : Nat) : (∃ k∈probes n q,send (phase k)=true) ↔ Hot n q := by
  induction q using Nat.strongRecOn generalizing n with
  | ind q ih =>
    rw [probes,Hot]
    split
    · rename_i u;simp [u]
    simp [←ih (q/13) (by omega)]

theorem behavior (p x y : Nat) :
    detector.eventually ((Cascade.code p plan).row (Growth.input x y)) ↔
      x≠p ∨ Hot (2+y) (y/13) := by
  rw [Cascade.behavior _ _ _ _ (planned p y)]
  exact or_congr Iff.rfl (labels _ _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
