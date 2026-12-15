import Rule30.CompassQueueFlareGroveGenerations

/-! When the advancing stem ends at phase three, the third bit
of each surviving flag reaches the marked phase on its own visit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)

def padded (i : Nat) (w : Word) := List.replicate i false++w
def terminal (w : Word) : Entry := ⟨target.mark,true::false::false::false::w⟩
def stepAt (k : Nat) := 6*k+5

def First (w : Word) (n : Nat) :=
  (∀ i<n, Active (atStep w i)) ∧ target.marked (atStep w n)

theorem skip (i : Nat) (w u : Word) :
    Path (side (rack (padded i w)++u)) (6*i) (side (rack w++u)) := by
  induction i with
  | zero => simp only [padded,List.replicate_zero,List.nil_append,Nat.mul_zero];exact Path.empty _
  | succ i ih =>
    rw [show padded (i+1) w=false::padded i w by
        simp [padded,List.replicate_succ],rack,List.append_assoc,
        show 6*(i+1)=6+6*i by omega]
    exact (dropLow _).nextPath ih

theorem lastTwo (w : Word) :
    Path (side (flag true++w)) 2 (terminal w) := by
  constructor
  · rfl
  intro i l
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact ⟨(by intro e;cases e),fun h => (by have a : (3:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e;cases e),fun h => (by have a : (4:Nat)=5 := congrArg Fin.val h.1;omega)⟩

theorem positive (d i : Nat) (w : Word) (h : (padded i (true::w)).length=2^d) :
    First (input d (padded i (true::w))) (stepAt (base d+i)) := by
  have g := (shift d h).nextPath (skip i _ _)
  rw [rack,List.append_assoc] at g
  have f := g.nextPath (lastTwo _)
  rw [show 6*base d+3+6*i+2=stepAt (base d+i) by unfold stepAt;omega] at f
  refine ⟨f.2,?_⟩
  unfold atStep state
  rw [show iterateSource next (initial program _) _=_ from f.1]
  exact ⟨rfl,rfl⟩

theorem recycle (n : Nat) :
    Path (side (stem (n+2))) 6 (side (stem (n+3))) := by
  have g := (cross (triple++stem n)).nextPath (grow (stem n))
  rw [stemAdd n 3]
  exact g

theorem continueGrowing (n k : Nat) :
    Path (side (stem (n+2))) (6*k) (side (stem (n+k+2))) := by
  induction k with
  | zero => exact Path.empty _
  | succ k ih =>
    rw [show n+(k+1)+2=n+k+3 by omega,show 6*(k+1)=6*k+6 by omega]
    exact ih.nextPath (recycle _)

def dark (d : Nat) := List.replicate (2^d) false
def renewal (d k : Nat) := 6*(base d+2^d+k)+3

theorem growth (d k : Nat) :
    Path (home (input d (dark d))) (renewal d k) (side (stem (fuel d+k))) := by
  have g := (shift d (w:=padded (2^d) []) (by simp [padded])).nextPath (skip (2^d) [] _)
  rw [padded,List.append_nil,show rack []++stem (fuel d)=stem (fuel d) by rfl] at g
  have l : 2≤fuel d := by unfold fuel;omega
  have z := continueGrowing (fuel d-2) k
  rw [show fuel d-2+2=fuel d by omega,show fuel d-2+k+2=fuel d+k by omega] at z
  rw [show renewal d k=6*base d+3+6*2^d+6*k by unfold renewal;omega]
  exact g.nextPath z

theorem negative (d j : Nat) :
    Active (atStep (input d (dark d)) j) :=
  (growth d j).2 j (by have h := Nat.zero_le (2^d); unfold renewal;omega)

theorem split (w : Word) :
    w=List.replicate w.length false ∨ ∃ i v, w=padded i (true::v) := by
  induction w with
  | nil => exact .inl rfl
  | cons b w ih =>
    cases b
    · rcases ih with h|⟨i,v,rfl⟩
      · left;rw [List.length_cons,List.replicate_succ,←h]
      · exact .inr ⟨i+1,v,by simp [padded,List.replicate_succ]⟩
    exact .inr ⟨0,w,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
