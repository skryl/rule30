import Rule30.HiddenFollowPathQuery
import Rule30.HiddenFollowPhaseTapInput

/-!
The finite implementation has a common absolute background at each
end. Padding at most 795 ordinary commands aligns the western period
without altering any requested address or any readout date.
-/
namespace Rule30.HiddenFollow.Phase.Path.Finite
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)
open Pair (Bits Initial)
open Ruler (frame)

def pad (m n : Nat) := (796-(n*(480*m+8))%796)%796
def setup {m : Nat} (b : Rows m) (n : Nat) :=
  program b n ++ List.replicate (pad m n) false

def zero (n : Nat) (f : Bits) : Bits := fun k => if k<n then f k else false

def row {m : Nat} (b : Rows m) (n : Nat) (f g : Bits) :=
  Pair.Converter.install 0
    (place (fun i => Tap.background 22 (-1-i).toNat) 0 22 (setup b n))
    (expand m (zero n f)) (expand m (zero n g))

variable {m n k : Nat} {f g : Bits}

theorem span_eq (b : Bool) (q : Nat) : distance (List.replicate q b)=q*span b := by
  induction q with
  | zero => simp [distance]
  | succ q ih =>
    rw [List.replicate_succ,distance,ih,Nat.succ_mul,Nat.add_comm]

theorem align (b : Rows m) (n : Nat) :
    ∃q,distance (setup b n)+40596*q=1194*(setup b n).length := by
  let s := n*(480*m+8)
  have z : width m+357*(480*m+8)=1194*count m := by unfold width count;omega
  have a := congrArg (fun r => n*r) z
  dsimp only at a
  rw [Nat.mul_add,Nat.mul_left_comm n 357,Nat.mul_left_comm n 1194] at a
  obtain ⟨d,e,_⟩ := balanced b n
  rw [setup,distance_append,span_eq,show span false=837 by rfl,List.length_append,
    List.length_replicate,d,e]
  exact ⟨7*((s+pad m n)/796),by unfold s pad;omega⟩

theorem west (b : Rows m) (n : Nat) (f g : Bits) (i : Int) (l : i< -↑(distance (setup b n))) :
    row b n f g i=Tap.background 22 (-1-i).toNat := by
  rw [row,Pair.Converter.west _ _ _ _ i (by omega),
    untouched _ _ _ _ i (.inl (by omega))]

theorem east (b : Rows m) (n : Nat) (f g : Bits) (i : Int) (l : 764+390*↑(slot m n)≤i) :
    row b n f g i=(Pair.cell false false).testBit ((i-764)%390).toNat := by
  have q : ∀r,slot m n≤r →
      expand m (zero n f) r=false ∧ expand m (zero n g) r=false := by
    intro r u
    rw [expand,expand]
    split
    · rename_i e
      have w : n≤index m r := by
        apply Nat.le_of_mul_le_mul_right (c:=stride m) _ (by unfold stride;omega)
        unfold slot at e u
        omega
      simp [zero,show ¬index m r<n by omega]
    exact ⟨rfl,rfl⟩
  have h := (Pair.exterior _ _ (fun _ => false) 0 _ (fun _ _ => rfl) q).2
    (i-(0+748)) (by unfold Pair.home;omega)
  rw [row,Pair.Converter.install,if_neg (by omega),if_neg (by omega),h,
    show i-(0+748)-16=i-764 by omega]

theorem installed (b : Rows m) (n : Nat) (f g : Bits) :
    Cold (row b n f g) 0 22 (setup b n) := by
  unfold row
  apply equal (cold _ _ _ _)
  intro i _ l
  exact (Pair.Converter.west _ _ _ _ _ l).symm

theorem extension (b : Rows m) (n : Nat) (f g : Bits) :
    Tap.Supply (row b n f g) (0-↑(distance (setup b n))) (22+13*(setup b n).length) := by
  apply Tap.supply
  intro i l
  obtain ⟨q,e⟩ := align b n
  rw [west _ _ _ _ _ (by omega),Tap.background,Tap.background,body,body,
    show (-1-i).toNat%1194=(0-↑(distance (setup b n))-1-i).toNat%1194 by omega,
    show (22+13*((-1-i).toNat/1194))%34=
        (22+13*(setup b n).length+13*((0-↑(distance (setup b n))-1-i).toNat/1194))%34 by omega]

theorem sub (b : Rows m) (l : k≤n) :
    Cold (row b n f g) 0 22 (program b k) := by
  have h : ∀r,k≤r → Cold (row b n f g) 0 22 (program b r) →
      Cold (row b n f g) 0 22 (program b k) := by
    intro r e
    induction r with
    | zero => rw [show k=0 by omega];exact id
    | succ r ih =>
      intro c
      by_cases a : k=r+1
      · rwa [a]
      rw [program] at c
      exact ih (by omega) (take c)
  exact h n l (take (installed _ _ _ _))

theorem lookup (b : Rows m) (l : k<n) (h : Initial f g k) :
    let x := row b n f g
    let t := date b k
    let d := (b k).answer
    Report x (-247) t d ∧ run x (t+383) (-383)=(!d) ∧
    ∀u,run (put (run x t) (-247) u) 383 (-383)=(!u) := by
  have e : Initial (zero n f) (zero n g) k := by
    constructor
    · rw [zero,zero,if_pos l,if_pos l];exact h.1
    intro i a
    rw [zero,zero,if_pos (by omega),if_pos (by omega)]
    exact h.2 i a
  exact arranged b (Pair.Converter.active _ _ _ _ (chosen_slot m e)) (sub _ l)

theorem absent (b : Rows m) (h : ∀i,i<n → (f i && g i)=false) (t : Nat) (d : Bool) :
    ¬Mark (run (row b n f g) t) (-247) d := by
  have z : ∀i,(expand m (zero n f) i && expand m (zero n g) i)=false := by
    intro i
    rw [expand,expand]
    split
    · rw [zero,zero]
      split
      · exact h _ (by assumption)
      rfl
    rfl
  have c := append (installed b n f g) (extension b n f g (247+t))
  have w := c.wait (t:=t) (fun j _ => Pair.Converter.absent _ _ _ _ z j)
  intro r
  apply dark (i:=-247-↑t) w (by omega) (by
    rw [distance_append,span_eq,show span true=1194 by rfl];omega) d
  intro i l
  rw [frame,show (-247:Int)-↑t+↑i+↑t= -247+↑i by omega]
  exact r i l

end Rule30.HiddenFollow.Phase.Path.Finite
