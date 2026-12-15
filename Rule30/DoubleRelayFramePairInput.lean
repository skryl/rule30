import Rule30.DoubleRelayFramePairSimulation

/-!
Two unconstrained binary inputs at a common entry of the same
machine. The input format gives the length of X in unary, then
a zero separator, then the two little-endian fields.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare hiding low
open Fixed (Bits)
open Wire (At site horizon origin)

def pack (xs ys : Bits) := List.replicate xs.length true++false::(xs++ys)
def parse : Nat → Bits → Bits × Bits
  | _,[] => ([],[])
  | n,true::bs => parse (n+1) bs
  | n,false::bs => (bs.take n,bs.drop n)

theorem parseAt (ws : Bits) (n j : Nat) :
    parse n (List.replicate j true++false::ws)=(ws.take (j+n),ws.drop (j+n)) := by
  induction j generalizing n with
  | zero => rw [Nat.zero_add];rfl
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,parse,ih,show j+1+n=j+(n+1) by omega]

theorem unpack (xs ys : Bits) : parse 0 (pack xs ys)=(xs,ys) := by
  rw [pack,parseAt,Nat.add_zero]
  simp

def bit (ys : Bits) := ys.headD false
def nextBit (ys : Bits) := ys.tail.headD false
def high (ys : Bits) := Frame.trim ys.tail.tail
def total (xs ys : Bits) := count xs.length ((high ys).length+1)
def digits (xs ys : Bits) := 11*total xs ys
def payload (xs ys : Bits) := deck xs (high ys) (nextBit ys) (bit ys)
def data (xs ys : Bits) := Wire.board (digits xs ys) (payload xs ys) false
def size (xs ys : Bits) := (Wire.site (digits xs ys) (digits xs ys)-7).toNat
def time (xs ys : Bits) := Window.date (horizon (digits xs ys))
def answerBit (xs ys : Bits) := mix (tm (value ys)) (low (value xs))

theorem fields (ys : Bits) : value (bit ys::nextBit ys::high ys)=value ys := by
  cases ys with
  | nil => rfl
  | cons l ys =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      change value (l::b::Frame.trim ys)=value (l::b::ys)
      simp only [value,Frame.trimValue]

theorem canonical (ys : Bits) : high ys=[] ∨ Frame.Peak (high ys) := Frame.peak _

theorem ready (xs ys : Bits) : At (digits xs ys) (data xs ys) (payload xs ys) false :=
  Wire.loaded (exactSize xs (high ys) (nextBit ys) (bit ys))

theorem prepared (xs ys : Bits) : Armed (data xs ys) origin := by
  have h := (ready xs ys).openKey.1
  rw [show (payload xs ys).length=digits xs ys from exactSize xs (high ys) (nextBit ys) (bit ys)] at h
  exact Window.armed h

theorem east (xs ys : Bits) :
    let m := digits xs ys
    Wire.East (data xs ys) (Wire.site m m+1) := by
  have r := (ready xs ys).east
  rw [show (payload xs ys).length=digits xs ys from exactSize xs (high ys) (nextBit ys) (bit ys),Wire.right,
    Nat.sub_self,Int.natCast_zero,Int.mul_zero,Int.add_zero] at r
  exact r

theorem bounds (xs ys : Bits) :
    let m := digits xs ys
    ↑(size xs ys)=Wire.site m m-7 ∧
    3*size xs ys≤365*m+456 ∧ 3*time xs ys≤715*m+939 := by
  have u : Wire.horizon (digits xs ys)=13*digits xs ys := rfl
  have r := Window.bounds (Wire.horizon (digits xs ys))
  have p := Window.pinLarge (Wire.horizon (digits xs ys))
  dsimp only
  unfold size time Wire.site Window.center
  omega

def patch (xs ys : Bits) := List.ofFn fun i : Fin (size xs ys) => data xs ys (origin+↑i.val)
def encoder : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := origin
  data w := patch (parse 0 w).1 (parse 0 w).2

theorem row (xs ys : Bits) : encoder.row (pack xs ys)=data xs ys := by
  funext i
  rw [Encoding.row]
  dsimp only [encoder]
  rw [unpack]
  dsimp only [patch]
  split
  · rename_i h
    rw [(prepared _ _).1 i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rule30.Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin+↑(i-origin).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [(east _ _).far _ (by have := (bounds xs ys).1;have : origin=9 := rfl;omega)]
  simp [Period.read]

theorem binary (xs ys : Bits) :
    let m := digits xs ys
    let x := encoder.row (pack xs ys)
    let t := time xs ys
    let r := answerBit xs ys
    let s := Wire.site m m
    let z := entry (value xs) (value ys)
    Wire.East x (s+1) ∧ x s=false ∧
    sim.Rel z x ∧
    (∃ rs : List Item, Observed x s (total xs ys) rs ∧ Run z rs (finish r)) ∧
    (Halts (Two.step code) (Two.stopped code) z ↔ Window.alarm.eventually x) ∧
    (Window.alarm.eventually x ↔ Column.detects x) ∧
    (Column.detects x ↔ r=true) ∧ Window.Report x r t ∧ Window.Rhythm x r 0 (t+1) := by
  have a := ready xs ys
  have d : (payload xs ys).length=digits xs ys := exactSize xs (high ys) (nextBit ys) (bit ys)
  have p : Wire.flow (payload xs ys) false=answerBit xs ys := by
    rw [payload,outcome (canonical ys),fields];rfl
  have f := complete (xs:=xs) (b:=nextBit ys) (l:=bit ys) (canonical ys) a
  have z := installed (xs:=xs) (b:=nextBit ys) (l:=bit ys) (canonical ys) a
  have v := a.report
  have g := a.beat
  have l := a.bit
  rw [fields] at z
  rw [fields,←show payload xs ys=deck xs (high ys) (nextBit ys) (bit ys) from rfl,d] at f
  rw [p,d] at v g
  rw [d] at l
  rw [Wire.horizon,Nat.sub_self] at g
  dsimp only
  rw [row]
  exact ⟨east _ _,l,z,f,sim.correct z,v.ever.trans v.hears.symm,v.hears,v,g⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
