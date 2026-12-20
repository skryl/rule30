import Rule30.BobbinRelayRailTwinStageRaceGuardStable

/-!
A one-way binary instruction tape. At every command boundary its
unread part consists of unchanged 908-ray literal records. This
holds for arbitrary finite prefixes of any infinite bit sequence.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Stable

abbrev Program := Nat → Bool

def record (b : Bool) := segment b (fun _ => false)
def stream (f : Program) (j : Nat) : Tape := fun i =>
  record (f (j+i/908)) (i%908)

theorem early (b : Bool) (x y : Tape) (i : Nat) (l : i<908) :
    segment b x i=segment b y i := by
  unfold segment
  simp only [Rec.concat]
  rw [if_pos (show i-195<713 by omega),if_pos (show i-195<713 by omega)]

theorem late (b : Bool) (x : Tape) (i : Nat) :
    segment b x (908+i)=x i := by
  unfold segment
  rw [Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega),
    show 908+i-195-713=i by omega]

theorem expose (f : Program) (j : Nat) :
    stream f j=segment (f j) (stream f (j+1)) := by
  funext i
  by_cases t : i<908
  · rw [stream,Nat.div_eq_of_lt t,Nat.add_zero,Nat.mod_eq_of_lt t]
    exact early _ _ _ _ t
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 908≤i by omega)
  rw [late,stream,stream,show j+(908+r)/908=j+1+r/908 by omega,
    show (908+r)%908=r%908 by omega]

theorem stable (f : Program) (j : Nat) :
    Repeat.unscan pulse (stream f j)=stream f j := by
  funext i
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rw [expose f j,segmentStable]
    by_cases t : i<908
    · exact early _ _ _ _ t
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 908≤i by omega)
    rw [late,late,ih _ (by omega)]

theorem repeatable {s : Tape} (e : Repeat.unscan pulse s=s) (r : Nat) :
    Repeat.unscan (train pulse [] r) s=s := by
  have concat (u v : Trace) (s : Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]
  induction r with
  | zero => rfl
  | succ r ih => rw [train,concat,e,ih]

theorem command (f : Program) (j : Nat) (u : Bool) :
    stream f j=order (f j) u (stream f (j+1)) := by
  have h : Repeat.unscan pulse (Rec.concat minus 713 (stream f (j+1)))=
      Rec.concat minus 713 (stream f (j+1)) := by
    unfold minus
    rw [preserve base,stable]
  rw [expose f j,order,load,tail,pad,pad,repeatable (stable f _)]
  rw [show minusBits.testBit=minus by rfl,repeatable h];rfl

theorem grouped (f : Program) (j : Nat) :
    stream f (2*j)=pairLoad (f (2*j)) (f (2*j+1)) (stream f (2*(j+1))) := by
  rw [command f (2*j) false,command f (2*j+1) true]
  rfl

theorem period (f : Program) (m l : Nat) (e : ∀j,m≤j → f (j+l)=f j) :
    Repeats (stream f 0) (908*m) (908*l) := by
  intro i hi
  simp only [stream,Nat.zero_add]
  rw [Nat.add_mul_div_left _ _ (by decide : 0<908),Nat.add_mul_mod_self_left,e _ (by omega)]

end Stable
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
