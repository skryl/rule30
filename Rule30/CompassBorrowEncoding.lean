import Rule30.CompassBorrowUse

/-!
An effective finite input. Use two low-first bits of A and the sign
and low-first magnitude of B. The two exterior words are fixed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Borrow
open Four.Signed (alarm)

def input (s : State) := s.port.c :: s.port.d :: Four.Signed.bits s.b
def parse : List Bool → State
  | c::d::w => ⟨⟨c.toNat+2*d.toNat,by cases c <;> cases d <;> decide⟩,Four.Signed.value w⟩
  | _ => ⟨0,0⟩

theorem parse.input (s : State) : parse (Borrow.input s)=s := by
  rw [Borrow.input,parse,Four.Signed.value.bits]
  congr 1
  apply Fin.ext
  exact s.low

def anchor (z : Int) := cut z+64*z+1
def size (z : Int) := (53-cut z).toNat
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
    else Watched.code.right.read (k-(patch s).length))=world z j
  split
  · rw [Four.Signed.tape.bit,← world.west z (anchor z-j-1).toNat]
    unfold anchor at *
    rw [show cut z+64*z+1-j-1=cut z+64*z-j by omega,
      show cut z+64*z-↑(cut z+64*z-j).toNat=j by omega]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show anchor (rank s)+↑(j-anchor z).toNat=j by unfold z at *;omega]
    rfl
  rename_i h
  have low : cut z≤ -1 := by cases z <;> rw [cut] <;> omega
  have a : (patch s).length=(53-cut z).toNat := by
    rw [patch,List.length_ofFn];rfl
  rw [world.east _ _ (by unfold anchor at *;omega)]
  simp [Watched.code,Period.read]

theorem prepare (s : State) : code.row (input s)=install s := by
  rw [encoded,parse.input]

theorem simulates (s : State) (n : Nat) :
    run (code.row (input s)) (64*n)=install (iterateSource next s n) := by
  rw [prepare,forever]

theorem halts (s : State) : Halts next stop s ↔ alarm.eventually (code.row (input s)) := by
  rw [prepare,exact_halt]

end Rule30.Rotor.Front.Pair.Compass.Borrow
