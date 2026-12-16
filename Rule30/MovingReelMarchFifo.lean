import Rule30.MovingReelMarchCachePass

/-!
Small certificates for 24-cell records. Each set bit of a cut mask
drops one eastern cell at the corresponding tick. Both choices for
the next neighbor are still checked, even at a cut.
-/
namespace Rule30.MovingReel.March.Fifo
open Drive (Program Command)
open Cache (At)
open Center (driven)
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (extend)

def trim (mask t w : Nat) := if mask.testBit t then w-1 else w

def advance (c : Command) (mask t w x : Nat) :=
  [driven x (c.left.testBit t)%2^(trim mask t w),
   driven (x+2^w) (c.left.testBit t)%2^(trim mask t w)]

def verify (c : Command) (mask v : Nat) (t w : Nat) : Nat → List Nat → Bool
  | 0,s => decide (24≤w) && s.all (fun x=>x%2^24 == v)
  | k+1,s =>
    (c.left.testBit t || s.all (fun x=>x.testBit 0 == c.low.testBit t)) &&
    verify c mask v (t+1) (trim mask t w) k (s.flatMap (advance c mask t w)).eraseDups

abbrev Good (c : Command) (x v mask : Nat) :=
  verify c mask v 0 37 26 [c.arm%8192+8192*x]=true

def Inside (c : Command) (mask v : Nat) (x : Row) (t : Nat) :=
  ∃w s,word x (-13) w∈s ∧ verify c mask v t w (26-t) s=true

variable {p : Program} {z : Row} {c : Command} {t x v mask : Nat}

theorem room {w k : Nat} {s : List Nat} (h : verify c mask v t w k s=true) : 24≤w := by
  induction k generalizing t w s with
  | zero =>
    rw [verify,Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
  | succ k ih =>
    rw [verify,Bool.and_eq_true] at h
    have f := ih h.2
    unfold trim at f
    split at f <;> omega

theorem Inside.next (l : t<26) (h : Inside c mask v z t) (e : z (-14)=c.left.testBit t) :
    (c.left.testBit t=true ∨ z (-13)=c.low.testBit t) ∧ Inside c mask v (step z) (t+1) := by
  obtain ⟨w,s,g,d⟩ := h
  have f := room d
  rw [show 26-t=26-(t+1)+1 by omega,verify,Bool.and_eq_true] at d
  refine ⟨?_,_,_,?_,d.2⟩
  · rcases Bool.or_eq_true_iff.mp d.1 with u|u
    · exact .inl u
    have a := List.all_eq_true.mp u _ g
    rw [beq_iff_eq,Center.word_bit _ _ (by omega),Int.natCast_zero,Int.add_zero] at a
    exact .inr a
  have r : trim mask t w≤w := by unfold trim;split <;> omega
  rw [←cropped _ _ _ w r,show (-13:Int)= -14+1 by decide,Center.Masks.word_next,e,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ r)]
  apply dedup _ _ [] (.inl _)
  apply List.mem_flatMap.mpr
  refine ⟨_,g,?_⟩
  rw [show (-14:Int)+1= -13 by decide]
  rcases extend z (-13) w with a|a <;> simp only [a,advance,List.mem_cons] <;> simp

theorem Inside.finish (h : Inside c mask v z 26) : word (view z (-13)) 0 24=v := by
  obtain ⟨w,s,g,d⟩ := h
  have f := room d
  rw [Nat.sub_self,verify,Bool.and_eq_true] at d
  have a := List.all_eq_true.mp d.2 _ g
  rw [beq_iff_eq,cropped _ _ _ _ f] at a
  rw [Center.words_equal (y:=z) (b:= -13) (fun i _=>by simp [view])]
  exact a

theorem applyStep (a : At p z t 24 x) (e : p t=some c) (g : Good c x v mask) :
    At p z (t+1) 24 v := by
  have b := Drive.pass (show Drive.skip p t 0=some c by rw [Drive.skip,Nat.add_zero,e]) a.west
    (Inside c mask v) (by
      intro l
      refine ⟨37,[c.arm%8192+8192*x],?_,g⟩
      rw [List.mem_singleton,show 37=13+24 by decide,joined,l,
        show (-13:Int)+↑(13:Nat)=0 by decide,a.data]) (fun l h u=>h.next l u)
  constructor
  · rw [nextStation,←Drive.chain]
    exact b.1
  rw [nextStation]
  exact (b.2 26 (by decide)).1.finish

end Rule30.MovingReel.March.Fifo
