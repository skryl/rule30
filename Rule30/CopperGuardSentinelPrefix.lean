import Rule30.CopperGuardSentinelVisit

/-!
If two equal-length inputs share a prefix then the entire
moving view above a cut is identical, for all ordinary ticks.
Coordinates here are relative to the physical program header.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Queue.Binary (age body)
open Queue.Fast (Clock)
open GuardFork (Socket)

def depth (p : Program) (w : Word) := 1+GuardFork.cost (program p) (guard w)

def strip (p : Program) (w : Word) (t : Nat) : Row :=
  fun i => Ruler.frame (seed p w) t (i-(socket p w).station)

def base (p : Program) : Clock := (socket p []).clock

theorem lower (p : Program) (w : Word) : w.length<depth p w := by
  have a := GuardFork.large (program p)
  have b := Nat.le_mul_of_pos_right (guard w).length (by omega : 0<GuardFork.span (program p))
  rw [length] at b
  unfold depth GuardFork.cost
  rw [length]
  omega

theorem beyond (p : Program) (w v : Word) :
    depth p w<(socket p (w++v)).command+1 := by
  change 1+GuardFork.cost (program p) (guard w)<GuardFork.index (program p) (guard (w++v))+1
  unfold GuardFork.index GuardFork.early GuardFork.cycle GuardFork.cost
  rw [append,List.length_append,Nat.add_mul]
  omega

theorem join (g : Bool → Word) (w v : Word) :
    GuardFork.blocks g (w++v)=GuardFork.blocks g w++GuardFork.blocks g v := by
  induction w with
  | nil => rfl
  | cons b w h => rw [List.cons_append,GuardFork.blocks,GuardFork.blocks,h,List.append_assoc]

theorem commonAge (p : Program) (w v u : Word) :
    age 0 (input p (w++v))%2^(depth p w+1)=age 0 (input p (w++u))%2^(depth p w+1) := by
  let a := true::GuardFork.blocks (GuardFork.literal (program p)) (guard w)
  have l : a.length=depth p w := by rw [List.length_cons,GuardFork.literalSize,depth,Nat.add_comm]
  have f (y : Word) : ∃ x, input p (w++y)=a++x := by
    rw [input,GuardFork.input,append,join,List.append_assoc]
    exact ⟨_,rfl⟩
  have r (x : Word) : age 0 (a++x)%2^(depth p w+1)=age 0 a%2^(depth p w+1) := by
    rw [age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul,Queue.Binary.appended,l,Nat.mul_add,
      Nat.mul_left_comm 2,Nat.add_right_comm,←Nat.mul_assoc (2^depth p w),←Nat.pow_succ,
      Nat.add_mul_mod_self_left]
  obtain ⟨x,h⟩ := f v
  obtain ⟨y,k⟩ := f u
  rw [h,k,r,r]

theorem equalCommand (p : Program) (w v : Word) (e : w.length=v.length) :
    (socket p w).command=(socket p v).command := by
  change GuardFork.index (program p) (guard w)=GuardFork.index (program p) (guard v)
  unfold GuardFork.index GuardFork.early GuardFork.cycle GuardFork.cost
  rw [length,length,e]

theorem upper (p : Program) (w v : Word) (z : Int) (l : (base p).tap (depth p w)≤z) :
    strip p (w++v) 0 z=(base p).row ((socket p (w++v)).entry (input p (w++v))) z := by
  rw [strip,seed,socket,GuardFork.physical,Ruler.origin]
  apply Socket.above
  exact Int.le_trans (Int.le_of_lt ((base p).decreasing (beyond p w v))) l

theorem together (p : Program) (w v u : Word) (e : v.length=u.length) (t : Nat)
    (z : Int) (l : (base p).tap (depth p w)≤z) :
    strip p (w++v) t z=strip p (w++u) t z := by
  have g : (socket p (w++v)).bias=(socket p (w++u)).bias := by
    change GuardBank.adjust (base p) ((socket p (w++v)).command+1)=
      GuardBank.adjust (base p) ((socket p (w++u)).command+1)
    rw [equalCommand p (w++v) (w++u) (by simp [e])]
  let n (y : Word) := (socket p (w++y)).entry (input p (w++y))
  have f : n v%2^(depth p w+1)=n u%2^(depth p w+1) := by
    unfold n Socket.entry
    rw [←Nat.add_mod_mod,←Nat.add_mod_mod _ (age 0 (input p (w++u))),commonAge p w v u,g]
  have a := ((base p).band _ _ _).mp (((base p).residue _ _ _).mpr f)
  have same (i : Int) (b : z≤i) : strip p (w++v) 0 i=strip p (w++u) 0 i := by
    rw [upper _ _ _ _ (by omega),upper _ _ _ _ (by omega)]
    by_cases h : i≤(base p).d
    · exact a i (Int.lt_of_lt_of_le ((base p).decreasing (Nat.lt_succ_self _)) (by omega)) h
    rw [(base p).fixed _ _ (by omega),(base p).fixed _ _ (by omega)]
  have frame (y : Word) : strip p y t=Ruler.frame (strip p y 0) t := by
    have c (s : Nat) : strip p y s=Ruler.frame ((socket p y).seed (input p y)) s := by
      funext i
      rw [strip,seed,socket,GuardFork.physical]
      rfl
    rw [c,c 0,Ruler.origin]
  rw [frame,frame]
  exact Ruler.same same _ _ (Int.le_refl _)

end Rule30.Copper.GuardSentinel
