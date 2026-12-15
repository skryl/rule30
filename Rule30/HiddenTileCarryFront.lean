import Rule30.HiddenTileCarryCode
import Rule30.HiddenTileDifferencePacket

/-!
An unrestricted first field uses ordinary literal double packets.
Only the subsequent fields pass through the signed compressor.
-/
namespace Rule30.HiddenTile.Carry
open Restart (Bits Job width duration gap prepend)
open Difference (detector twice doubled)

def front (fields : Bits → Fields) (w : Bits) := (fields w).headD []
def tail (fields : Bits → Fields) (w : Bits) := chain (fields w).tail

def hybrid (fields : Bits → Fields) :=
  prepend (fun w => (front fields w).length) (fun w => twice (front fields w)) (tail fields)

theorem direct (w : Bits) : (twice w).count true≠w.length ↔ value w≠0 := by
  have c : w.count true+w.count false=w.length := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [List.count_cons] <;> omega
  rw [(doubled w).2]
  unfold value
  omega

theorem detects (fields : Bits → Fields) (w : Bits) :
    detector.eventually ((hybrid fields).row w) ↔ ¬∀ v∈fields w, value v=0 := by
  rw [hybrid,Restart.any,direct,tail]
  change _ ∨ hit (chain _) ↔ _
  rw [(records _).2.2,front]
  cases fields w with
  | nil => simp [show value []=0 by rfl]
  | cons v vs =>
    by_cases e : value v=0 <;> simp [e]

theorem spaceHybrid (fields : Bits → Fields) (w : Bits) :
    ((hybrid fields).data w).length≤114714+535552*(fields w).flatten.length := by
  have h := records (fields w).tail
  have u := cost _ h.2.1
  have v := (doubled (front fields w)).1
  have len : (fields w).flatten.length =
      (front fields w).length+(fields w).tail.flatten.length := by
    unfold front
    cases fields w <;> simp
  simp only [hybrid,Restart.prepend,Restart.install,List.length_ofFn,Restart.base,
    Restart.total,Difference.stop,Balance.launch,Balance.port,Balance.time,tail]
  unfold gap
  omega

open Balance (launch)
open Difference (slot doubleBlock gate)

def initial (rs : List Job) := prepend List.length twice (fun _ => rs)

theorem exterior (rs : List Job) (w : Bits) (i : Int)
    (h : launch w.length (twice w).length+234≤i) :
    (initial rs).row w i=Station.code.right.read (i-(launch w.length (twice w).length+234)).toNat := by
  rw [Encoding.row]
  simp only [initial,prepend,Restart.install,List.length_ofFn]
  unfold launch Balance.port Balance.time Restart.base at *
  rw [if_neg (by omega)]
  dsimp only
  rw [dif_neg (by omega)]
  congr 1
  omega

theorem replace (rs : List Job) (u v : Bits) (b : Bool) (i : Int) :
    let j := slot (u++b::v).length u.length
    (initial rs).row (u++b::v) i=
      if j≤i ∧ i<j+16560 then (doubleBlock b).testBit (i-j).toNat
      else (initial rs).row (u++false::v) i := by
  dsimp only
  have l : (u++false::v).length=(u++b::v).length := by simp
  have d : (twice (u++false::v)).length=(twice (u++b::v)).length := by
    rw [(doubled _).1,(doubled _).1,l]
  by_cases h : i<launch (u++b::v).length (twice (u++b::v)).length+234
  · have r (w : Bits) (hi : i<launch w.length (twice w).length+234) :
        (initial rs).row w i=Restart.plant w.length (twice w)
          (width rs) (Restart.chain rs) i :=
      Restart.ready List.length twice (fun _ => rs) w i hi
    rw [r _ h,r _ (by rw [d,l]; exact h),Restart.plant,Restart.plant,
      show gate (u++false::v).length (twice (u++false::v)).length=
        gate (u++b::v).length (twice (u++b::v)).length by rw [d,l]]
    split
    · rename_i e
      rw [if_neg (by
        unfold gate Difference.stop slot at *
        rw [(doubled _).1] at e
        simp only [List.length_append,List.length_cons] at *
        omega),d,l]
    have g := Difference.doubleReplace u v b i
    change ((Difference.code (u++b::v).length).row (twice (u++b::v))) i=
      if _ then _ else ((Difference.code (u++false::v).length).row (twice (u++false::v))) i at g
    rw [Difference.encoded,Difference.encoded] at g
    exact g
  rw [exterior _ _ _ (by omega),exterior _ _ _ (by rw [d,l];omega),d,l,if_neg (by
    unfold launch Balance.port Balance.time slot at *
    rw [(doubled _).1] at h
    omega)]

end Rule30.HiddenTile.Carry
