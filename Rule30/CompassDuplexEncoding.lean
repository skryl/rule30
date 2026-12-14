import Rule30.CompassDuplexCounter
import Rule30.CompassFourSignedEncoding

/-!
One encoding for both directions and both values of the auxiliary
mode bit. The initial word consists of direction, mode, sign, and
little-endian magnitude. The two tails are independent of all inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex

def left : Period :=
  ⟨List.ofFn fun i : Fin 1962 => Clock.wall 0 (40+i.val),by rw [List.length_ofFn];decide⟩

def right : Period :=
  ⟨List.ofFn fun i : Fin 155 => rail 0 (9+i.val),by rw [List.length_ofFn];decide⟩

theorem left.bit (n : Nat) : left.read n=Clock.wall 0 (40+n) := by
  simp only [left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<1962
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1962 := ⟨n-1962,by omega⟩
    rw [← Nat.add_assoc,Clock.space _ _ (by omega),
      show (k+1962)%1962=k%1962 by omega,ih k (by omega)]

theorem right.bit (n : Nat) : right.read n=rail 0 (9+n) := by
  simp only [right,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  rw [rail,rail,sky,sky,show (31-(9+↑(n%155:Nat)+(↑(0:Nat):Int)))%155=
    (31-(9+↑n+↑(0:Nat)))%155 by omega]

def input (s : State) := s.b :: s.e :: Four.Signed.bits s.y
def parse : List Bool → State
  | b::e::w => ⟨b,e,Four.Signed.value w⟩
  | _ => ⟨false,false,0⟩

theorem parse.input (s : State) : parse (Duplex.input s)=s := by
  simp [Duplex.input,parse,Four.Signed.value.bits]

def anchor (z : Int) := cut z+310*z+1
def size (z : Int) := (8-cut z).toNat
def patch (s : State) :=
  List.ofFn fun i : Fin (size (rank s)) => install s (anchor (rank s)+i.val)

def code : Encoding where
  left := left
  right := right
  start w := anchor (rank (parse w))
  data w := patch (parse w)

theorem encoded (w : List Bool) : code.row w=install (parse w) := by
  let s := parse w
  let z := rank s
  funext j
  rw [Encoding.row]
  change (if j<anchor z then left.read (anchor z-j-1).toNat else
    let k := (j-anchor z).toNat
    if h : k<(patch s).length then (patch s).get ⟨k,h⟩
    else right.read (k-(patch s).length))=world s.b s.e z j
  split
  · rw [left.bit,← world.west s.b s.e z (anchor z-j-1).toNat]
    unfold anchor at *
    rw [show cut z+310*z+1-j-1=cut z+310*z-j by omega,
      show cut z+310*z-↑(cut z+310*z-j).toNat=j by omega]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show anchor (rank s)+↑(j-anchor z).toNat=j by unfold z at *;omega]
    rfl
  rename_i h
  rw [right.bit,← world.east s.b s.e z]
  have low : cut z≤ -40 := by cases z <;> rw [cut] <;> omega
  have a : (patch s).length=(8-cut z).toNat := by
    rw [patch,List.length_ofFn];rfl
  congr 1
  unfold anchor at *
  omega

theorem prepare (s : State) : code.row (input s)=install s := by
  rw [encoded,parse.input]

theorem simulates (s : State) (n : Nat) :
    run (code.row (input s)) (310*n)=install (iterateSource next s n) := by
  rw [prepare,forever]

theorem halts (s : State) : Halts next stop s ↔ alarm.eventually (code.row (input s)) := by
  rw [prepare,exact_halt]

end Rule30.Rotor.Front.Pair.Compass.Duplex
