import Rule30.DoubleTapePentRadixTripleCubeAnd

/-! Fixed exteriors for the simultaneous inputs. After two deletions
the gate output is the complete next CTS input, at phase zero again. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube
open Hub (replace)
open Pair (bits)
open Birch (Exterior)
open Tag (rules original original_live)

def returned (x : Row) := run (run (run x 9295) period) period

theorem Flow.restart {x : Row} {h b c a d q : Bool} (g : Flow x h b c a d q) :
    Tag.Loaded (returned x) (if q then 0 else 3) := by
  have z := g.station.next
  rw [show rules 1=Tag.pop from rfl,Tag.erase] at z
  have y := z.next
  rw [show rules 2=Tag.pop from rfl,Tag.erase] at y
  change Packet (returned x) (Station.deck (stream rules) 3) (bits q false false) at y
  rw [show Station.deck (stream rules) 3=Station.deck (stream rules) 0 from Tag.repeats.same] at y
  cases q <;> exact y

def install (y : Row) (f : List Bool → Row) (a d t : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => y (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (t+11+a) => f w (-↑a+↑i.val)

theorem fixed {t : Nat} (f : List Bool → Row)
    (west : ∀w (j : Int),j<0 → f w j=run original t j)
    (east : ∀w (j : Int),(↑t:Int)+11≤j → f w j=false) :
    ∃e : Encoding,∀w,e.row w=f w := by
  obtain ⟨a,d,l,_,u⟩ := Tag.repeats.exterior
  have h := Tag.west u t
  refine ⟨install (run original t) f (a+t) d t l,fun w => ?_⟩
  funext j
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [h.read l,show (-1:Int)-↑(a+t+(-↑(a+t)-j-1).toNat)=j by omega]
    exact (west _ _ (by omega)).symm
  split
  · rw [show -(↑(a+t):Int)+↑(j- -↑(a+t)).toNat=j by omega]
  rw [east _ _ (by omega)]
  simp [Period.read]

theorem And.fixed (m : Nat) :
    ∃e : Encoding,∀h j,e.row [h,j]=pair (orbit original (Tag.base m)) h j := by
  let f := fun w : List Bool =>
    pair (orbit original (Tag.base m)) (w[0]?.getD false) (w[1]?.getD false)
  have u : ∃e : Encoding,∀w,e.row w=f w := by
    apply Cube.fixed (t:=period*Tag.base m+60242)
    · intro w z l
      rw [run_add]
      exact (cells _ _ _).2.2 _ (by omega) (by omega)
    intro w z l
    rw [show f w z=run (orbit original (Tag.base m)) 60242 z from
      (cells _ _ _).2.2 _ (by omega) (by omega),orbit,←run_add]
    exact Tag.east _ _ l
  obtain ⟨e,r⟩ := u
  exact ⟨e,fun _ _ => r _⟩

theorem And.experiment (m : Nat) :
    ∃e : Encoding,
      e.row [true,true]=run (orbit original (Tag.base m)) 60242 ∧
      (∀h j h' j' z,e.row [h,j] z≠e.row [h',j'] z ↔
        (z=4289 ∧ h≠h') ∨ (z=4294 ∧ j≠j')) ∧
      ∀h j,let x := e.row [h,j]
        Flow x h (!j) (!j) (h ^^ (!j)) (!j) (h && j) ∧
        Outcome x (h ^^ (!j)) (!j) ∧
        Tag.Loaded (returned x) (if h && j then 0 else 3) := by
  obtain ⟨e,r⟩ := And.fixed m
  have g := revisit original_live m
  refine ⟨e,?_,fun h j h' j' z => ?_,fun h j => ?_⟩
  · rw [r,natural g]
  · rw [r,r,support]
  rw [r]
  exact ⟨gate g h j,report g h j,(gate g h j).restart⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube
