import Rule30.CompassGrowthCounterRaceImpulseFamily

/-!
One common finite interval per input length and fixed
periodic exteriors on both sides. Splitting at the origin
gives independent physical encodings of the two weights.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Pulse (Word)
open Queue.Flare (bit)
open Stop (detector)

def rightSide : Period where
  bits := List.ofFn fun i : Fin 143 => bit (12+↑i.val)
  positive := by rw [List.length_ofFn];decide

theorem rightSide_read (k : Nat) : rightSide.read k=bit (12+↑k) := by
  simp only [rightSide,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  exact Queue.Flare.same (by omega)

def beginAt (n : Nat) := Race.start (3*timer n n)
def endAt (n : Nat) := (858:Int)*↑(padding n)
def span (n : Nat) := (endAt n-beginAt n).toNat
@[irreducible] def patch (w : Word) :=
  List.ofFn fun i : Fin (span (Grid.width w)) => (load w).initial (beginAt (Grid.width w)+i.val)

def code : Encoding where
  left := Stop.exterior
  right := rightSide
  start w := beginAt (Grid.width w)
  data := patch

def detects (w : Word) := detector.eventually (code.row w)

variable {n i j : Nat}

theorem past (p : i≤n) (j : Nat) (s : Int) (h : s<beginAt n) :
    (layout n i j).initial s=ether s := by
  have u : 3^i≤3^n := Nat.pow_le_pow_right (by decide) p
  have b : s<0 := by unfold beginAt Race.start at h;omega
  have g : s<Race.start (3*(layout n i j).timer) := by
    unfold beginAt at h;dsimp only [Race.start,layout,timer] at *;omega
  rw [Layout.initial,if_pos b,Layout.west]
  have w := Race.outside _ 0 _ g
  rwa [seed,if_pos b] at w

theorem future (i j : Nat) (s : Int) (h : endAt n≤s) :
    (layout n i j).initial s=ether s := by
  have v := Grid.lowFirst n j
  have w : (layout n i j).ray<s := by
    unfold endAt at h
    dsimp only [Layout.ray,Layout.pin,Layout.base,Layout.day,Rebound.pin,layout]
    omega
  rw [Layout.initial,if_neg (by unfold endAt at h;omega)]
  exact (layout n i j).aim.2 0 (Nat.zero_le _) _ (by omega)

theorem encoded (w : Word) : code.row w=(load w).initial := by
  funext s
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [Stop.exterior_read,load,past (Grid.bounds w).1 _ _ h,ether]
    apply Queue.Flare.same
    unfold beginAt Race.start at *
    omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show beginAt (Grid.width w)+↑(s-beginAt (Grid.width w)).toNat=s by omega]
  rename_i h
  simp only [patch,List.length_ofFn,span] at h
  rw [rightSide_read,load,future _ _ _ (by omega),ether]
  simp only [patch,List.length_ofFn,span]
  apply Queue.Flare.same
  unfold endAt beginAt Race.start at *
  omega

theorem uniform (w : Word) :
    code.start w=beginAt (Grid.width w) ∧ (code.data w).length=span (Grid.width w) := by
  refine ⟨rfl,?_⟩
  change (patch w).length=_
  rw [patch,List.length_ofFn]

theorem atInput (p : i≤n) (q : j≤n) :
    code.row (Grid.input n i j)=(layout n i j).initial := by
  obtain ⟨_,a,b,c⟩ := Grid.parse p q
  rw [encoded,load,a,b,c]

theorem separate {i' j' : Nat} (p : i≤n) (q : j≤n) (u : i'≤n) (v : j'≤n) (s : Int) :
    (s<0 → code.row (Grid.input n i j) s=code.row (Grid.input n i j') s) ∧
    (0≤s → code.row (Grid.input n i j) s=code.row (Grid.input n i' j) s) := by
  rw [atInput p q,atInput p v,atInput u q]
  exact disjoint ..

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
