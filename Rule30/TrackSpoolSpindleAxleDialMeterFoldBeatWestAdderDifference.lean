import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderCompare

/-!
In an equal-input trial, changing any one generated subtraction digit
is sufficient to switch the independent second addition. The one-cell
trial does not update a redundant copy or reload the downstream flag.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 6000
set_option maxHeartbeats 2550000

def diagonal (v : List Bool) : Word := v.map fun a=>(a,a)
def idle : Nat → List Op → List Op
  | 0,l => flush++l
  | n+1,l => word (false,true) ++ idle n l
def changed : State := (acc true,true,true,false,false)
def carried : State := (acc true,true,false,true,true)

variable {x : Row} {l : List Op} {s t k n : Nat} {r : State}

theorem equalCommand (a : Bool) (u : List Bool) (l : List Op) :
    short (reverseOperand (diagonal (a::u)))++l=idle u.length l := by
  induction u generalizing a with
  | nil => rfl
  | cons b u ih =>
    have e : reverseOperand (diagonal (a::b::u))=(a,!a)::reverseOperand (diagonal (b::u)) :=
      rfl
    have d : reverseOperand (diagonal (b::u))≠[] := by simp [diagonal,reverseOperand]
    have f : select (a,!a) (reverseOperand (diagonal (b::u)))=(false,true) := by
      cases a <;> cases b <;> rfl
    rw [e,short,if_neg d,List.append_assoc,ih,f,List.length_cons,idle]

theorem launchEq (a : Bool) (u : List Bool) (v : Word) :
    Slot (board (diagonal (a::u)) v) 6 (idle u.length (carryIn v)) (entry false false) := by
  have z : compare (diagonal (a::u)) v=
      word (false,false)++idle u.length (carryIn v) := by
    rw [compare,equalCommand]
    cases a <;> rfl
  have f : Slot (board (diagonal (a::u)) v) 0 (word (false,false)++idle u.length (carryIn v))
      (entry false false) := by
    rw [←z]
    exact ready _
  exact f.exec

theorem Slot.live (g : Slot x t (idle n l) (entry false false)) (a : k≤n) :
    Slot x (t+6*k) (idle (n-k) l) (entry false false) := by
  induction k generalizing n t with
  | zero => simpa using g
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [idle] at g
      rw [show t+6*(k+1)=t+6+6*k by omega,Nat.succ_sub_succ_eq_sub]
      exact ih g.exec (by omega)

theorem Slot.flipDigit (g : Slot x t l (entry false false)) :
    Slot (alter x t 4 true) 0 l changed := by
  have z := sites x t 4 true
  exact ⟨g.west.replace true,
    (z.2 _ (by decide)).trans g.a,(z.2 _ (by decide)).trans g.b,
    (z.2 _ (by decide)).trans g.d,(z.2 _ (by decide)).trans g.result⟩

theorem propagate (h : r=changed ∨ r=carried) :
    (word (false,true)).foldl tick r=carried ∧
    flush.foldl tick r=entry false true := by
  rcases h with rfl|rfl <;> decide +kernel

theorem Slot.cross (g : Slot x t (idle n l) r) (h : r=changed ∨ r=carried) :
    Slot x (t+6*n+6) l (entry false true) := by
  induction n generalizing t r with
  | zero =>
    rw [idle] at g
    have d := g.run
    rw [show flush.length=6 by rfl,←Carrier.add,(propagate h).2] at d
    exact d
  | succ n ih =>
    rw [idle] at g
    have d := g.run
    rw [show (word (false,true)).length=6 by rfl,←Carrier.add,(propagate h).1] at d
    rw [show t+6*(n+1)+6=t+6+6*n+6 by omega]
    exact ih d (Or.inr rfl)

theorem intervention (a : Bool) (u : List Bool) (v : Word) (z : k≤u.length) :
    let w := diagonal (a::u)
    let x := board w v
    let t := 6+6*k
    let i : Int := 4-↑t
    let d := 6*(u.length-k)+6
    let y := Guard.trial x t i true
    Rule30.run x t i=false ∧ y i=true ∧
    (∀j,j≠i → y j=Rule30.run x t j) ∧
    Rule30.run y d (8-↑(t+d:Nat))=true ∧
    upper x (t+d+3) v.length=first v+second v+1 ∧
    upper (alter x t 4 true) (d+3) v.length=first v+second v := by
  let w := diagonal (a::u)
  have g := (launchEq a u v).live z
  have f := g.flipDigit.cross (Or.inl rfl)
  rw [Nat.zero_add] at f
  have p := f.raw.2
  rw [flag,location] at p
  have ne : w≠[] := by simp [w,diagonal]
  have r := (branch ne v).2.2.1
  have e : first w=second w := by
    have eq (s : List Bool) : first (diagonal s)=second (diagonal s) := by
      induction s with
      | nil => rfl
      | cons b s ih =>
        simp only [first,second,diagonal,List.map_cons,number] at *
        exact congrArg (fun n=>b.toNat+2*n) ih
    exact eq _
  rw [decide_eq_true e,show testAt w=6+6*k+(6*(u.length-k)+6) by
    unfold testAt w diagonal;rw [List.length_map,List.length_cons];omega] at r
  exact ⟨g.raw.1,if_pos rfl,fun _ h=>if_neg h,p,r,f.issue.2.2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
