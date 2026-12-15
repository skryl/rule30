import Rule30.ForwardLoomStrideView

/-! Physical placement depends on length and two independent
distances. The only other argument is the leading frame bit.
No per-input strobe factor is used in this initial row. -/
namespace Rule30.SparseTag.Sync
open ForwardLoom.Duel (Layout Enough)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open ForwardLoom.Toggle (mark)
open Focus.Path (seed)

def wait (N : Nat) := common (N/14-4)
def ticks (N : Nat) := (seed program).P*wait N
def reserve (N : Nat) := Duel.budget N*wait N
def distance (N i : Nat) := 2*(reserve N+i)+(Duel.sense N).toNat
def layout (N m n : Nat) : Layout program where
  east := distance N m
  west := distance N n
  address := Duel.address N
  age := wait N
def plan (m n : Nat) := layout (Duel.size m n) m n
def template (N : Nat) (b : Bool) :=
  launch (Duel.address N) [b]+2^(Duel.address N+2)*wait N-wait N

def compile (f : Bits → Layout program) (g : Bits → Nat) : Encoding where
  left := (ForwardLoom.Switch.code (fun _ => []) (fun _ => .third)).left
  right := Watched.code.right
  start w := (f w).left
  data w := List.ofFn fun i : Fin (f w).width =>
    (f w).direct (g w) ((f w).left+↑i.val)

theorem compiled (f : Bits → Layout program) (g : Bits → Nat) (w : Bits) :
    (compile f g).row w=(f w).start (g w) := by
  funext i
  rw [Encoding.row]
  dsimp only [compile]
  split
  · rename_i h
    rw [Layout.plate _ _ _ h]
    simp only [ForwardLoom.Switch.code,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,Layout.matchesStart]
    rw [show (f w).left+↑(i-(f w).left).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [Layout.blank _ _ _ (by omega)]
  simp [Watched.code,Period.read]

def code := compile (fun w => layout w.length (Duel.leftCount w) (Duel.rightCount w))
    fun w => template w.length (Duel.flag w)

def start (m n : Nat) (b : Bool) := code.row (Duel.raw m n b)

theorem supplied (m n : Nat) : wait (Duel.size m n)=common (m+n) := by
  rw [wait,show Duel.size m n/14-4=m+n by dsimp [Duel.size];omega]

theorem aligned (m n : Nat) (b : Bool) :
    (plan m n).Aligned b (template (Duel.size m n) b) := by
  refine ⟨wait (Duel.size m n),?_⟩
  unfold template
  apply Nat.sub_add_cancel
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (Nat.le_add_left ..)

theorem limit (N : Nat) : ticks N≤reserve N := by
  apply Nat.mul_le_mul_right
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem enough (m n : Nat) : Enough (plan m n).east (plan m n).ticks := by
  change 32*ticks (Duel.size m n)≤143*distance (Duel.size m n) m
  have a := limit (Duel.size m n)
  unfold distance
  omega

theorem installed (m n : Nat) (b : Bool) :
    start m n b=(plan m n).start (template (Duel.size m n) b) := by
  rw [start,code,compiled]
  simp only [Duel.length,Duel.leftValue,Duel.rightValue,Duel.flagValue]
  rfl

end Rule30.SparseTag.Sync
