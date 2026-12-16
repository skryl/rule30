import Rule30.CompassGrowthCounterRacePairTagShiftColumnLive

/-!
Begin the observations four updates earlier than on the spatial
board. This supplies all eleven samples of the first command
without a preloaded register, a date or a first-command exception.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column
open Queue.Flare (bit)

def warm (n : Nat) (p : Option Nat) := run (field n p) 93
def base (n : Nat) := Race.start (n+1)-195
def far (n : Nat) := stopAt n+93

@[irreducible] def material (n : Nat) (p : Option Nat) :=
  List.ofFn fun i : Fin (far n-base n).toNat =>
    warm n p (base n+↑i.val)

def install : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := base (number w)
  data w := material (number w) (cursor w)

variable {n m k : Nat} {p q : Option Nat} {j : Int}

private theorem outer (h : legal n p) (l : j<base n) :
    warm n p j=bit (12+39*↑(93:Nat)+j) := by
  have e : warm n p j=run ether 93 j := by
    apply light_cone
    intro i _ b
    exact below h _ (by unfold base at l;omega)
  rw [e,periodic]

theorem installed {w : Tape} (a : number w=n) (b : cursor w=p) (h : legal n p) :
    install.row w=warm n p := by
  funext j
  rw [Encoding.row]
  dsimp only [install]
  rw [a,b]
  split
  · rename_i l
    rw [Stop.exterior_read,outer h l]
    apply Queue.Flare.same
    unfold base Race.start at *
    omega
  split
  · simp only [material,List.get_eq_getElem,List.getElem_ofFn]
    rw [show base n+↑(j-base n).toNat=j by omega]
  rename_i l
  simp only [material,List.length_ofFn] at l
  rw [warm,high_blank n p 93 j (by unfold far at l;omega)]
  simp [Watched.code,Period.read]

theorem warm_dry (n : Nat) : install.row (finite n)=run (dry n) 93 := by
  rw [installed (plain_code n).1 (plain_code n).2 (by simp [legal]),warm,field]

theorem warm_wet (h : k≤n) : install.row (extra n k)=run (wet n k) 93 := by
  rw [installed (marked_code h).1 (marked_code h).2 (by simp [legal,h]),warm,field]

theorem divided (h : legal n p) (g : legal m p) (q : Option Nat) (j : Int) :
    (j<0 → warm n p j=warm m p j) ∧
    (0≤j → warm n p j=warm n q j) := by
  have west {a : Nat} (e : legal a p) (l : j<0) :
      warm a p j=run (match p with | none => ether | some k => lower (k+1)) 93 j := by
    cases p with
    | none => exact Race.before _ _ (by unfold head amount;omega)
    | some k =>
      have u := e k rfl
      exact beneath (by unfold amount;omega : k+1<amount a) (by unfold change;omega)
        (by omega)
  have east (r : Option Nat) (l : 0≤j) : warm n r j=run (dry n) 93 j := by
    cases r with
    | none => rfl
    | some k => exact above _ _ _ (by unfold right change;omega)
  constructor
  · intro l;rw [west h l,west g l];cases p <;> rfl
  intro l;rw [east p l,east q l]

theorem same_size (h : k≤n) :
    install.start (extra n k)=install.start (finite n) ∧
    (install.data (extra n k)).length=(install.data (finite n)).length := by
  have f (a : Nat) (p : Option Nat) :
      (material a p).length=(far a-base a).toNat := by simp only [material,List.length_ofFn]
  dsimp only [install]
  rw [(marked_code h).1,(plain_code n).1,f,f]
  exact ⟨rfl,rfl⟩

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
