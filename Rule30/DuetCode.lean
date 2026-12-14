import Rule30.DuetPulse

/-!
The compiler uses exactly eight keys for every function on four states.
Each 16-bit entry encodes eight keys, two bits apiece, low pair first.
-/
namespace Rule30.Watched.Control.Motion.Duet.Sync

def predict : List Key → State → State
  | [],i => i
  | o::os,i => predict os (transform o i)

def digits : Nat → Nat → List Key
  | 0,_ => []
  | n+1,u => (match u%4 with
    | 1 => .swap
    | 2 => .fold
    | _ => .spin) :: digits n (u/4)

def words : Nat → Nat
  | 0 => 0x29002040412022009800a9001800a200042018601a1018802240a24018202280
  | 1 => 0x61051000494412554101924460019401190199046084680110919101a001884
  | 2 => 0x9210800044002180944082001921a00011041094121044802100a1001944a080
  | 3 => 0x2890095006442840081095005040200041940000066404259a00254006492080
  | 4 => 0x65455440480110804004424120419541184464046241a404121184046901890
  | 5 => 0x4a1004604880066048006800688046504820682048a046210481125046201a50
  | 6 => 0x4210650066045510619062106940109049446a00688412401040184819801900
  | 7 => 0x60864900680419010486440494011004a006640488404840600540011804124
  | 8 => 0x900954010009810900089001095a50055001080461018102400a4001950a210
  | 9 => 0x4254600048105440654060806a40108449506840689046444000442512001864
  | 10 => 0xa5086206550940081908a00624088406040620069001920865088004420a800
  | 11 => 0x8904280425108400a4081806100864042006180661041109200810051042510
  | 12 => 0x2884094441952a00848084004100250041804410119106482940984004212210
  | 13 => 0x62464844a400640420465106600550466804840489004900655044011940424
  | 14 => 0x8840a0042409240868081946400910064806194490050000940860055409900
  | _ => 0x8a008200621282008800a1061200860062042504a5011202880080006502800

def keys (f : Map) : List Key :=
  digits 8 (words ((f 2).val + 4*(f 3).val) >>> (16*((f 0).val+4*(f 1).val)))

set_option maxHeartbeats 30000000 in
private theorem table :
    ∀ a b c d : State, ∀ i : State,
      predict (keys (perm a b c d)) i=perm a b c d i := by decide +kernel

theorem all (f : Map) (i : State) : predict (keys f) i=f i := by
  have e : perm (f 0) (f 1) (f 2) (f 3)=f := by
    funext j
    rcases ((show ∀ j : State,j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) j) with rfl|rfl|rfl|rfl <;> rfl
  have h := table (f 0) (f 1) (f 2) (f 3) i
  rw [e] at h
  exact h


theorem eight (f : Map) : (keys f).length=8 := by
  have h (n x : Nat) : (digits n x).length=n := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [digits,List.length_cons,ih]
  exact h _ _

end Rule30.Watched.Control.Motion.Duet.Sync
