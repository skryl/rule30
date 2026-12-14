import Rule30.CompassPulseHandoff
import Rule30.CompassFourSignedEncoding

/-!
A single effective encoding for all word lengths and starting
counts. Encode each bit of the control word with a leading 1,
then a 0 separator, then the little-endian initial count.
Both exteriors are fixed zero periods.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse
open Four.Signed (digits)

def pack : Word → Word → Word
  | [], w => false::w
  | a::t, w => true::a::pack t w

def parse : Word → Word × Word
  | true::a::t => let p := parse t; (a::p.1,p.2)
  | false::w => ([],w)
  | _ => ([],[])

theorem parsed (a w : Word) : parse (pack a w)=(a,w) := by
  induction a with
  | nil => rfl
  | cons b t ih => rw [pack,parse,ih]

def input (a : Word) (b : Nat) := pack a (digits b)
def job (a : Word) (b : Nat) := Job.make a (digits b).length
def task (w : Word) := Job.make (parse w).1 (parse w).2.length
def initial (w : Word) := Watched.pack (parse w).2

theorem counted (a : Word) (b : Nat) :
    task (input a b)=job a b ∧ initial (input a b)=b := by
  rw [input,task,initial,parsed,job]
  refine ⟨rfl,?_⟩
  have e := Four.Signed.value.bits (↑b)
  have h : (↑(Watched.pack (digits b)):Int)=↑b := by
    simpa [Four.Signed.bits,Four.Signed.value,show ¬(b:Int)<0 by omega] using e
  change Watched.pack (digits b)=b
  omega

namespace Job
variable (q : Job)
def start (b : Nat) := min q.low (-2*↑(q.time b+q.offset:Nat))
def patch (b : Nat) := List.ofFn fun i : Fin (1-q.start b).toNat =>
  q.install b (q.start b+i.val)
end Job

def code : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start w := (task w).start (initial w)
  data w := (task w).patch (initial w)

theorem encoded (w : Word) : code.row w=(task w).install (initial w) := by
  let q := task w
  let b := initial w
  funext j
  rw [Encoding.row]
  change (if j<q.start b then Watched.code.right.read (q.start b-j-1).toNat else
    let k := (j-q.start b).toNat
    if h : k<(q.patch b).length then (q.patch b).get ⟨k,h⟩
    else Watched.code.right.read (k-(q.patch b).length))=q.install b j
  split
  · rename_i h
    rw [q.bounded b j (.inl h)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [Job.patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show q.start b+↑(j-q.start b).toNat=j by omega]
  rename_i h
  simp only [Job.patch,List.length_ofFn] at h
  rw [q.bounded b j (.inr (by omega))]
  simp [Watched.code,Period.read]

theorem prepare (a : Word) (b : Nat) : code.row (input a b)=(job a b).install b := by
  rw [encoded,(counted a b).1,(counted a b).2]

/-- No common bound on the initial B. The chosen width retains
its entire value on a nonzero control word. -/
theorem retained (a : Word) (b n : Nat) (h : zero a=false) :
    let q := job a b
    q.decode (q.gate b n) q.width=b := by
  let q := job a b
  have z : zero q.a=false := h
  have lo : b<2^q.width := by
    have lt : b<2^(b.log2+1) := Nat.lt_log2_self
    exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide)
      (by simp [q,Job.width,job,Job.make,digits]))
  change q.decode (q.gate b n) q.width=b
  rw [q.registers _ _ _ (.inl (Nat.le_refl _)),Job.value,if_neg (by simp [z]),
    Nat.mod_eq_of_lt lo]

end Rule30.Rotor.Front.Pair.Compass.Pulse
