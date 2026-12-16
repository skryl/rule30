import Rule30.DoubleRelayBobbinTrackTypes

/-! A finite input stores an arbitrary bit script at exactly one cell per bit. Each prefix emits one bit and leaves the next script after one more low. A second bank can cancel its incoming parity by broadcast. -/
namespace Rule30.DoubleRelay.Bobbin.Track

set_option Elab.async false

namespace Script

def exclusive (q : Bool) : List Bool → List Bool
  | [] => []
  | x::xs => q :: exclusive (q ^^ x) xs

def parity (q : Bool) : List Bool → Bool
  | [] => q
  | x::xs => parity (q ^^ x) xs

/-- Differences over the binary field, with a specified left neighbor. -/
def diff (q : Bool) : List Bool → List Bool
  | [] => []
  | x::xs => (q ^^ x) :: diff x xs

def encode : List Bool → List Bool
  | [] => []
  | b::bs => diff false (encode bs ++ [b])

def padded (n : Nat) (bs : List Bool) := List.replicate n false ++ encode bs

theorem length_diff (q : Bool) (bs : List Bool) :
    (diff q bs).length=bs.length := by
  induction bs generalizing q with
  | nil => rfl
  | cons x xs ih => simp [diff,ih]

theorem length_encode (bs : List Bool) : (encode bs).length=bs.length := by
  induction bs with
  | nil => rfl
  | cons x xs ih => simp [encode,length_diff,ih]

theorem length_padded (n : Nat) (bs : List Bool) : (padded n bs).length=n+bs.length := by
  simp [padded,length_encode]

theorem undo (q : Bool) (u : List Bool) (b : Bool) :
    exclusive q (diff q (u++[b]))=q::u ∧ parity q (diff q (u++[b]))=b := by
  induction u generalizing q with
  | nil => cases b <;> cases q <;> exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.cons_append,diff,exclusive,parity,show (q ^^ (q ^^ x))=x by
      cases q <;> cases x <;> rfl]
    exact ⟨congrArg (List.cons _) (ih x).1,(ih x).2⟩

theorem consume (n : Nat) (b : Bool) (bs : List Bool) :
    exclusive false (padded n (b::bs))=padded (n+1) bs ∧
    parity false (padded n (b::bs))=b := by
  induction n with
  | zero => exact undo false (encode bs) b
  | succ n ih =>
    rw [padded,List.replicate_succ,List.cons_append,exclusive,parity,
      show (false ^^ false)=false from rfl,←padded]
    exact ⟨congrArg (List.cons _) ih.1,ih.2⟩

theorem shift (q r : Bool) (cs : List Bool) :
    (exclusive (q ^^ r) cs).map (fun t => q ^^ t)=exclusive r cs ∧
    parity (q ^^ r) cs=(q ^^ parity r cs) := by
  induction cs generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [exclusive,List.map_cons,exclusive,parity,parity,
      show (q ^^ (q ^^ r))=r by cases q <;> cases r <;> rfl,
      show ((q ^^ r) ^^ x)=(q ^^ (r ^^ x)) by cases q <;> cases r <;> cases x <;> rfl]
    exact ⟨congrArg (List.cons _) (ih _).1,(ih _).2⟩

theorem consumeFrom (q : Bool) (n : Nat) (b : Bool) (bs : List Bool) :
    (exclusive q (padded n (b::bs))).map (fun t => q ^^ t)=padded (n+1) bs ∧
    parity q (padded n (b::bs))=(q ^^ b) := by
  have h := shift q false (padded n (b::bs))
  rwa [Bool.xor_false,(consume n b bs).1,(consume n b bs).2] at h

end Script

end Rule30.DoubleRelay.Bobbin.Track
