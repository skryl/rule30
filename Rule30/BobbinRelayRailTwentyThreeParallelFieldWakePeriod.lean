import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeWaves

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The gain stage can run forever from a literal periodic suffix.
Any number of inverse preparation steps before it cost only one
additional 152-ray block per tick. The prepared orbit therefore
still starts in a finite patch on a fixed periodic background.
-/

namespace Field.Wake
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat}

def stream (k : Nat) : Tape := fun r => field k gain empty (r%152)
def stock := stream 0

private theorem prefixEq (k : Nat) (w : List Bool) (s t : Tape) :
    ∀r<width w,field k w s r=field k w t r := by
  induction w with
  | nil => simp [width]
  | cons b w ih =>
    intro r l
    rw [width] at l
    rw [field,field,Rec.concat,Rec.concat]
    split
    · rfl
    exact ih _ (by omega)

theorem peel (k : Nat) : stream k=field k gain (stream k) := by
  funext r
  by_cases a : r<152
  · rw [stream,Nat.mod_eq_of_lt a]
    exact prefixEq _ _ _ _ _ a
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 152≤r)
  have f := congrFun (tail gain k (stream k)) i
  change field k gain (stream k) (152+i)=stream k i at f
  rw [f,stream,stream,show (152+i)%152=i%152 by omega]

theorem unique (e : s=field k gain s) : s=stream k := by
  funext r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases a : r<152
    · rw [e,peel]
      exact prefixEq _ _ _ _ _ a
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 152≤r)
    have g : drop s 152=s := by
      conv => lhs; rw [e]
      exact tail gain _ _
    have f : drop (stream k) 152=stream k := by
      conv => lhs; rw [peel]
      exact tail gain _ _
    exact (congrFun g i).trans ((ih i (by omega)).trans (congrFun f i).symm)

theorem copies : stock=prefixTape gain stock := by
  unfold stock
  rw [←rawField]
  exact peel _

theorem stable : Stable stock := by
  apply unique (k:=0)
  conv => lhs; rw [copies,passiveAll]
  rw [rawField]

theorem transit (k : Nat) : send (phase k) (stream k)=stream (k+1) := by
  apply unique
  conv => lhs; rw [peel,slide]

theorem consume (d : drop x n=stream k) (p : Carry) :
    drop (send p x) (n+152)=stream (k+1) := by
  rw [Rec.split,shift,d]
  conv => lhs; rw [peel]
  exact (eat k gain _ _ (by decide)).trans (transit k)

theorem clear (d : drop x n=stream k) (u : Trace) :
    drop (Repeat.unscan u x) (n+152*u.length)=stream (k+u.length) := by
  induction u generalizing n k x with
  | nil => simpa [Repeat.unscan] using d
  | cons p u ih =>
    rw [Repeat.unscan,List.length_cons,show n+152*(u.length+1)=n+152+152*u.length by omega,
      show k+(u.length+1)=k+1+u.length by omega]
    exact ih (consume d p)

theorem restore (d : drop x n=stock) (u : Trace) (l : u.length%12=0) :
    drop (Repeat.unscan u x) (n+152*u.length)=stock := by
  rw [clear (k:=0) d,Nat.zero_add]
  have e (w : List Bool) : field u.length w empty=field 0 w empty := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [field,field,ih]
      simp only [value,small,Ripple.wheel,l]
  funext r
  rw [stock,stream,stream,e]

end Field.Wake

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
