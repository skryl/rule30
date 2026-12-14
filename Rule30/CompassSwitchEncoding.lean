import Rule30.CompassSwitchCounter

/-!
One encoding for every signed walk and all controller states.
The initial word consists of memory H, direction B, sign and
little-endian magnitude. The two tails are independent of all inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch

def input (s : State) := s.h :: s.b :: Four.Signed.bits s.y
def parse : List Bool → State
  | h::b::w => ⟨h,b,Four.Signed.value w⟩
  | _ => ⟨false,false,0⟩

theorem parse.input (s : State) : parse (Switch.input s)=s := by
  simp [Switch.input,parse,Four.Signed.value.bits]

def anchor (z : Int) := cut z+64*z+1
def size (z : Int) := (28-cut z).toNat
def patch (s : State) :=
  List.ofFn fun i : Fin (size (rank s)) => install s (anchor (rank s)+i.val)

def code : Encoding where
  left := Four.Signed.tape
  right := Watched.code.right
  start w := anchor (rank (parse w))
  data w := patch (parse w)

theorem encoded (w : List Bool) : code.row w=install (parse w) := by
  let s := parse w
  let z := rank s
  funext j
  rw [Encoding.row]
  change (if j<anchor z then Four.Signed.tape.read (anchor z-j-1).toNat else
    let k := (j-anchor z).toNat
    if h : k<(patch s).length then (patch s).get ⟨k,h⟩
    else Watched.code.right.read (k-(patch s).length))=world (trend s) z j
  split
  · rw [Four.Signed.tape.bit,← world.west (trend s) z (anchor z-j-1).toNat]
    unfold anchor at *
    rw [show cut z+64*z+1-j-1=cut z+64*z-j by omega,
      show cut z+64*z-↑(cut z+64*z-j).toNat=j by omega]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show anchor (rank s)+↑(j-anchor z).toNat=j by unfold z at *;omega]
    rfl
  rename_i h
  have low : cut z≤ -40 := by cases z <;> rw [cut] <;> omega
  have a : (patch s).length=(28-cut z).toNat := by
    rw [patch,List.length_ofFn];rfl
  rw [world.east _ _ _ (by unfold anchor at *;omega)]
  simp [Watched.code,Period.read]

theorem prepare (s : State) : code.row (input s)=install s := by
  rw [encoded,parse.input]

theorem simulates (s : State) (n : Nat) :
    run (code.row (input s)) (64*n)=install (iterateSource next s n) := by
  rw [prepare,forever]

theorem halts (s : State) : Halts next stop s ↔ alarm.eventually (code.row (input s)) := by
  rw [prepare,exact_halt]

end Rule30.Rotor.Front.Pair.Compass.Switch
