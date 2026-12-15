import Rule30.HiddenTileHollySerialTail

/-! Uniform fixed exteriors for arbitrary finite command streams.
The western word, its orientation and the blank eastern word
are independent of the length and of all commands. -/
namespace Rule30.HiddenTile.Holly.Home.Serial

open Rotor.Front.Pair.Compass (bit)

abbrev Input := List Bool
abbrev Program := Input → Codebook
abbrev Start := Input → Value

def west : Period := ⟨List.ofFn (fun j : Fin 101 => bit (-↑j.val)),by
  rw [List.length_ofFn];decide⟩
def east : Period := ⟨[false],by decide⟩
def width (n : Nat) := (11-left (anchor n)).toNat
def plate (L : Input → Int) (N : Input → Nat) (z : Input → Row) : Encoding where
  left := west
  right := east
  start := L
  data w := List.ofFn fun j : Fin (N w) => z w (L w+↑j.val)

def encode (p : Program) (i : Start) :=
  plate (fun w => left (anchor (p w).length)) (fun w => width (p w).length)
    (fun w => mount (p w) (i w))

theorem west.read (k : Nat) : west.read k=bit (-↑k) := by
  simp only [west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact bit.same (by omega)

theorem width.bound (n : Nat) : width n≤10817+709278*n := by
  unfold width left anchor period
  omega

theorem size (p : Program) (i : Start) (w : Input) :
    ((encode p i).data w).length≤10817+709278*(p w).length := by
  rw [encode,plate,List.length_ofFn]
  exact width.bound _

theorem plate.read (L : Input → Int) (N : Input → Nat) (z : Input → Row)
    (w : Input) (a : N w=(11-L w).toNat) (b : ∀k : Nat,z w (L w-1-↑k)=bit (-↑k))
    (j : Int) (l : j<11) : (plate L N z).row w j=z w j := by
  rw [Encoding.row]
  simp only [plate,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [west.read,←b,show L w-1-↑(L w-j-1).toNat=j by omega]
  rw [dif_pos (by omega),show L w+↑(j-L w).toNat=j by omega]

theorem actual (p : Program) (i : Start) (w : Input) (j : Int) (l : j<11) :
    (encode p i).row w j=mount (p w) (i w) j :=
  plate.read (fun v => left (anchor (p v).length)) (fun v => width (p v).length)
    (fun v => mount (p v) (i v)) w rfl (initial (p w) (i w)).exterior j l

theorem loaded (p : Program) (i : Start) (w : Input) :
    Loaded ((encode p i).row w) (p w) (i w) := by
  constructor
  · intro j l
    rw [actual _ _ _ _ (by omega)]
    exact (initial (p w) (i w)).base j l
  intro j l
  have u : Holly.width (entry (i w))≤11 := (by decide : ∀v : Value,Holly.width (entry v)≤11) _
  rw [actual _ _ _ _ (by omega)]
  exact (initial (p w) (i w)).word j l

theorem fixedExteriors (p : Program) (i : Start) :
    ∃e : Encoding,e.left=west ∧ e.right=east ∧
      ∀w,(e.data w).length≤10817+709278*(p w).length ∧ Loaded (e.row w) (p w) (i w) ∧
        ∀t,detector.fires (run (e.row w) t) ↔
          ∃k,k≤(p w).length ∧ t=anchor k ∧ value (p w) (i w) k=4 :=
  ⟨encode p i,rfl,rfl,fun w => ⟨size p i w,loaded p i w,(loaded p i w).spatial⟩⟩

end Rule30.HiddenTile.Holly.Home.Serial
