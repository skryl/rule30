import Rule30.DoubleRelaySkipSimulation

/-!
Each input field is arbitrary. The size is set by their widths
before the orbit is started, even when different strips are
activated. The final detector retains the same time and site.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare hiding low
open Fixed (Bits)
open Wire (At site horizon origin)
open Pair (pack unpack)

theorem bankSize (u : Task) (bs : Bits) (j : Nat) :
    (bank u bs j).length+j=j*2^bs.length := by
  induction bs generalizing j with
  | nil => simp [bank]
  | cons b bs ih =>
    rw [bank,List.length_append,List.length_replicate,List.length_cons,Nat.pow_succ,
      Nat.mul_comm (2^bs.length),←Nat.mul_assoc,Nat.mul_comm j 2]
    have := ih (2*j)
    omega

theorem bankLength (u : Task) (bs : Bits) : (bank u bs 1).length+1=2^bs.length := by
  simpa using bankSize u bs 1

theorem interval (b c : Bool) (bs : Bits) : (level b c bs).length=3*2^bs.length := by
  have d := bankLength .debit (c::bs)
  rw [List.length_cons,Nat.pow_succ] at d
  have a := bankLength (.pair b) bs
  simp only [level,front,back,List.length_append,List.length_singleton]
  omega

theorem spans (b : Bool) (bs : Bits) : (levels (b::bs)).length+2=3*2^bs.length := by
  induction bs generalizing b with
  | nil => rfl
  | cons c bs ih =>
    rw [levels,List.length_append,interval,List.length_cons,Nat.pow_succ]
    have := ih c
    omega

def count (w : Nat) : Bits → Nat
  | [] => 2^w+3
  | _::bs => 2^w+5*2^bs.length-1

theorem sizePlan (xs ys : Bits) :
    (plan (bank .turn xs 1) ys).length=count xs.length ys := by
  have t := bankLength .turn xs
  cases ys with
  | nil =>
    rw [plan,List.length_append,count]
    change _+4=_
    omega
  | cons b bs =>
    have a := spans b bs
    have v := bankLength .preDebit bs
    have z := bankLength .preCredit bs
    simp only [plan,introY,prep,optional,route,count,List.length_append,List.length_singleton]
    omega

def total (xs ys : Bits) := count xs.length (Frame.trim ys)
def digits (xs ys : Bits) := 11*total xs ys
def payload (xs ys : Bits) := tape (setup xs ys)
def data (xs ys : Bits) := Wire.board (digits xs ys) (payload xs ys) false
def size (xs ys : Bits) := (Wire.site (digits xs ys) (digits xs ys)-7).toNat
def time (xs ys : Bits) := Window.date (horizon (digits xs ys))

theorem exactSize (xs ys : Bits) : (payload xs ys).length=digits xs ys := by
  rw [payload,(strand _ false).1,setup,sizePlan]
  rfl

theorem resultBit (xs ys : Bits) : Wire.flow (payload xs ys) false=verdict xs ys :=
  (strand _ _).2.trans (complete xs ys).update

theorem ready (xs ys : Bits) : At (digits xs ys) (data xs ys) (payload xs ys) false :=
  Wire.loaded (exactSize xs ys)

theorem prepared (xs ys : Bits) : Armed (data xs ys) origin := by
  have h := (ready xs ys).openKey.1
  rw [show (payload xs ys).length=digits xs ys from exactSize xs ys] at h
  exact Window.armed h

theorem east (xs ys : Bits) :
    let m := digits xs ys
    Wire.East (data xs ys) (Wire.site m m+1) := by
  have r := (ready xs ys).east
  rw [show (payload xs ys).length=digits xs ys from exactSize xs ys,Wire.right,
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
  data w := patch (Pair.parse 0 w).1 (Pair.parse 0 w).2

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
    let r := verdict xs ys
    let s := Wire.site m m
    let z := entry (value xs) (value ys)
    Wire.East x (s+1) ∧ x s=false ∧
    sim.Rel z x ∧
    (∃ rs : List Item, Observed x s (total xs ys) rs ∧ Run z rs (finish r)) ∧
    (Halts (Two.step code) (Two.stopped code) z ↔ Window.alarm.eventually x) ∧
    (Window.alarm.eventually x ↔ Column.detects x) ∧
    (Column.detects x ↔ r=true) ∧ Window.Report x r t ∧ Window.Rhythm x r 0 (t+1) := by
  have a := ready xs ys
  have d := exactSize xs ys
  have p := resultBit xs ys
  have z := track a (validPlan (strip .turn xs) (Frame.trim ys)) (complete xs ys)
  have f := z.seen
  rw [←show payload xs ys=tape (setup xs ys) from rfl,d,setup,sizePlan] at f
  have v := a.report
  have g := a.beat
  have l := a.bit
  rw [p,d] at v g
  rw [d] at l
  rw [Wire.horizon,Nat.sub_self] at g
  dsimp only
  rw [row]
  exact ⟨east _ _,l,z.coupled,⟨_,f,z.stage.move⟩,sim.correct z.coupled,
    v.ever.trans v.hears.symm,v.hears,v,g⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
