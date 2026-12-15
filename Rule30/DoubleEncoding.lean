import Rule30.DoubleTemporal

/-!
One finite binary input and two fixed periodic tails. The first
sixteen bits give the mask, then four bits give A, low bit first.
A continuation bit before each bit of B separates the signed words.
The left period is 155 cells and the right side is blank.
-/
namespace Rule30.Double
open Rotor.Front.Pair.Compass
open Four.Signed (bits value tape)
open Mask (Table)

private def pair : List Bool → List Bool → List Bool
  | [], v => false::v
  | a::u, v => true::a::pair u v

private def unpair : List Bool → List Bool × List Bool
  | true::a::w =>
    let p := unpair w
    (a::p.1,p.2)
  | false::v => ([],v)
  | _ => ([],[])

private theorem unpair_pair (u v : List Bool) : unpair (pair u v)=(u,v) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [pair,unpair,ih]

private def phase (a : Fin 16) := List.ofFn fun i : Fin 4 => a.val.testBit i.val

def input (m : Table) (s : State) :=
  List.ofFn m ++ (phase s.a ++ pair (bits s.b) (bits s.c))

def parse (w : List Bool) : Table × State :=
  let m : Table := fun i => w[i.val]?.getD false
  let tail := w.drop 16
  let a : Fin 16 := ⟨Watched.pack (tail.take 4)%16,by omega⟩
  let p := unpair (tail.drop 4)
  (m,⟨a,value p.1,value p.2⟩)

theorem parse_input (m : Table) (s : State) : parse (input m s)=(m,s) := by
  have a : (fun i : Fin 16 => (input m s)[i.val]?.getD false)=m := by
    funext i
    have l : i.val<(List.ofFn m).length := by rw [List.length_ofFn];exact i.isLt
    rw [input,List.getElem?_append_left l,List.getElem?_eq_getElem l]
    simp only [Option.getD_some,List.getElem_ofFn]
  have b : (input m s).drop 16=phase s.a ++ pair (bits s.b) (bits s.c) :=
    List.drop_left' List.length_ofFn
  have d : (phase s.a).length=4 := List.length_ofFn
  have e : ∀ i : Fin 16, (⟨Watched.pack (phase i)%16,Nat.mod_lt _ (by decide)⟩ : Fin 16)=i :=
    by decide +kernel
  simp only [parse,a,b,List.take_left' d,List.drop_left' d,unpair_pair,e,
    Four.Signed.value.bits]

namespace Compiler
open Mask
variable (c : Compiler) (m : Table) (s : State)

def left (m : Table) (s : State) := Borrow.cut (-(last m s))+64*(-last m s)+1
def size := (c.edge m s-left m s+1).toNat
def patch := List.ofFn fun i : Fin (c.size m s) => c.install m s (left m s+↑i.val)

theorem extent :
    left m s+↑(c.patch m s).length-1=c.edge m s ∧
    span m s+c.padding≤(c.patch m s).length/64 := by
  rw [patch,List.length_ofFn]
  have l : Borrow.cut (-(last m s))≤ -1 := by
    cases (-last m s) <;> rw [Borrow.cut] <;> omega
  have e := span_eq m s
  unfold size left edge position origin
  omega

/-- The compiler and even the table may depend on the input. The
exteriors are fixed across both preparation methods and every program. -/
def encoding (f : Table → Compiler) (decode : List Bool → Table × State) : Encoding where
  left := tape
  right := Watched.code.right
  start w := left (decode w).1 (decode w).2
  data w := (f (decode w).1).patch (decode w).1 (decode w).2

theorem encoded (f : Table → Compiler) (d : List Bool → Table × State) (w : List Bool) :
    (encoding f d).row w=(f (d w).1).install (d w).1 (d w).2 := by
  let m := (d w).1
  let s := (d w).2
  let c := f m
  funext j
  rw [Encoding.row]
  change (if j<left m s then tape.read (left m s-j-1).toNat else
    let k := (j-left m s).toNat
    if h : k<(c.patch m s).length then (c.patch m s).get ⟨k,h⟩
    else Watched.code.right.read (k-(c.patch m s).length))=c.install m s j
  split
  · rw [Four.Signed.tape.bit,← world.west (c.terminal m s) (-last m s) (left m s-j-1).toNat,
      install]
    unfold left at *
    rw [show Borrow.cut (-last m s)+64* -last m s-
      ↑(Borrow.cut (-last m s)+64* -last m s+1-j-1).toNat=j by omega]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show left m s+↑(j-left m s).toNat=j by omega]
  have e := (c.extent m s).1
  rw [(c.rightmost m s).2 j (by omega)]
  simp [Watched.code,Period.read]

end Compiler

def encoder := Compiler.encoding stored parse
def warmEncoder := Compiler.encoding stored fun w =>
  let p := parse w
  (p.1,Mask.prev p.1 p.2)

theorem prepare (m : Table) (s : State) : encoder.row (input m s)=install m s := by
  rw [encoder,Compiler.encoded,parse_input]
  rfl

theorem prepare_warm (m : Table) (s : State) :
    warmEncoder.row (input m s)=Stored.warm m s := by
  simp only [warmEncoder,Compiler.encoded,parse_input]
  rfl

theorem readback (m : Table) (s : State) :
    let w := input m s
    Stored.decode (encoder.row w) (encoder.start w+↑(encoder.data w).length-1)
      ((encoder.data w).length/64)=some (m,s) := by
  dsimp only
  rw [prepare]
  have h := (stored m).extent m s
  have k : encoder.start (input m s)=Compiler.left m s := by simp [encoder,Compiler.encoding,parse_input]
  have l : encoder.data (input m s)=(stored m).patch m s := by simp [encoder,Compiler.encoding,parse_input]
  rw [k,l,h.1]
  exact Stored.recover _ _ h.2

end Rule30.Double
