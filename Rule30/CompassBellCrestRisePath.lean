import Rule30.CompassBellCrestRiseWrite

/-!
One slot and one signed rank in the original tape suffice.
The rest of the address is a base-nine path.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Plan (Target Slot erase pack)
open Pulse (Word)
open Aligned (colours originPhase residue)

def root (v : Word) (i : Nat) : Key :=
  v[i]?.map (fun x => ((residue target i,rank (phase false) (v.take i)),x))

private theorem indexed (q : target.Phase) (r : Int) (v : Word) (i : Nat) :
    (ink q r (v.map some))[i]?.getD none=
      v[i]?.map (fun x => ((Aligned.shift target q i,r+rank q (v.take i)),x)) := by
  induction v generalizing q r i with
  | nil => simp [ink]
  | cons b v ih =>
    cases i with
    | zero =>
      rw [List.take_zero,show rank q []=0 from rfl,Int.add_zero,
        Aligned.still target q 0 (Nat.zero_mod _)]
      rfl
    | succ i =>
      simp only [List.map_cons,ink,List.getElem?_cons_succ,List.take_succ_cons,
        Aligned.increment,ih]
      cases b with
      | false => rfl
      | true =>
        rw [show rank q (true::v.take i)=delta q+rank (target.inc q) (v.take i) from rfl,
          ←Int.add_assoc]
        rfl

theorem beginAt (v : Word) (i : Nat) :
    (tagged (target.start v))[i]?.getD none=root v i := by
  cases v with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp [tagged,Target.start,ink,root,pack]
  | cons b v =>
    have l : max 1 (b::v).length=(b::v).length := Nat.max_eq_right (by simp)
    simp only [tagged,Target.start,pack,l,Nat.sub_self,List.replicate_zero,List.append_nil]
    have g := indexed (phase false) 0 (b::v) i
    rw [Int.zero_add] at g
    exact g

def digit (z : Key) (j : Nat) : Key := (output z)[j]?.getD none

def path (v : Word) : Nat → Nat → Key
  | 0, i => root v i
  | d+1, i => digit (path v d (i/target.width)) (i%target.width)

theorem empty (j : Nat) : digit none j=none := by
  simp [digit,output,List.getElem?_replicate]
  split <;> rfl

theorem child (u : List Key) (i j : Nat) (l : j<target.width) :
    (u.flatMap output)[target.width*i+j]?.getD none=digit (u[i]?.getD none) j := by
  induction u generalizing i with
  | nil => simp [empty]
  | cons z u ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [width];exact l)]
      rfl
    | succ i =>
      rw [Nat.mul_succ,List.getElem?_append_right (by rw [width];omega),width,
        show target.width*i+target.width+j-target.width=target.width*i+j by omega]
      exact ih i

theorem lookup (u : List Key) (i : Nat) :
    (u.flatMap output)[i]?.getD none=
      digit (u[i/target.width]?.getD none) (i%target.width) := by
  have v := child u (i/target.width) (i%target.width) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at v
  exact v

theorem independent {w v : Word} {d : Nat} (i : Nat)
    (b : root w (i/target.width^d)=root v (i/target.width^d)) :
    path w d i=path v d i := by
  induction d generalizing i with
  | zero => rw [Nat.pow_zero,Nat.div_one] at b;exact b
  | succ d ih =>
    rw [path,path,ih (i/target.width)]
    rwa [Nat.div_div_eq_div_mul,←Nat.pow_succ']

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
