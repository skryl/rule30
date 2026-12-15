import Rule30.HiddenTileRelayCheck
import Rule30.HiddenTileLaunch

/-!
A single pulse reads successive hidden symbols, one every 68 ticks.
In increasing site order the triple for b has labels 0,b,b. The
lower tape can be any sequence of such triples.
-/
namespace Rule30.HiddenTile.Relay

open Ruler (frame)

abbrev Data := Nat → Bool
def tail (a : Data) : Data := fun i => a (i+1)

def tags (a : Data) (q : Int) :=
  if q%3=0 then false else a ((-1-q).toNat/3)

def Cold (x : Row) (j : Int) (a : Data) (t : Nat) :=
  ∀ i<j, x i=braid (tags a) t (i-j)

def block (b : Bool) := 2^52*tile b+2^26*tile b+tile false

def seam : Stage := table false 68

def Warm (x : Row) (j : Int) (a : Data) :=
  Cold x j a 0 ∧ seam.On x j

variable {x : Row} {j : Int} {a : Data}

theorem Cold.next {t k p : Nat} (h : Cold (frame x t) j a t)
    (w : Strip (frame x t) j k p) (l : 2≤k) (g : p%4=clock false t%4) :
    Cold (frame x (t+1)) j a (t+1) := by
  have u (i : Int) (hi : i<j+2) : frame x t i=braid (tags a) t (i-j) := by
    by_cases v : i<j
    · exact h i v
    have s := w.trim (m:=2) (q:=clock false t%2^2) l g
    have z := s (i-j).toNat (by omega)
    rw [show j+↑(i-j).toNat=i by omega,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega),Bool.true_and] at z
    rw [z,braid,tags,if_pos (by omega),lane,show ((i-j)%26).toNat=(i-j).toNat by omega]
  intro i hi
  have e := advance (braid (tags a) 0) t (i-j)
  rw [idle,idle] at e
  rw [advance,u _ (by omega),u _ (by omega),u _ (by omega),e,
    show i+1-j=i-j+1 by omega,show i+2-j=i-j+2 by omega]

theorem Cold.more (h : Cold x j a 0) : Cold x (j-78) (tail a) 0 := by
  intro i hi
  rw [h _ (by omega),braid,braid,tags,tags,
    show ((i-(j-78))/26)%3=((i-j)/26)%3 by omega]
  unfold tail
  rw [show (-1-(i-(j-78))/26).toNat/3+1=(-1-(i-j)/26).toNat/3 by omega]
  rw [lane,lane,show (i-(j-78))%26=(i-j)%26 by omega]

theorem blockBits : ∀ b, ∀ i : Fin 78, (block b).testBit i.val =
    braid (tags (fun _ => b)) 0 (↑i.val-78) := by
  decide +kernel

theorem Cold.word (h : Cold x j a 0) : Strip x (j-78) 78 (block (a 0)) := by
  intro i hi
  have z : (block (a 0)).testBit i=braid (tags (fun _ => a 0)) 0 (↑i-78) :=
    blockBits _ ⟨i,hi⟩
  rw [h _ (by omega),z,show j-78+↑i-j=↑i-78 by omega,braid,braid,tags,tags,
    show (-1-(↑i-78: Int)/26).toNat/3=0 by omega]

set_option maxHeartbeats 2000000 in
theorem align : ∀ b, ∀ i : Fin seam.count, i.val < (table b 0).count ∧
    (table b 0).width i.val=seam.width i.val+78 ∧
    (table b 0).value i.val=2^78*seam.value i.val+block b := by
  decide +kernel

theorem Warm.enter (h : Warm x j a) :
    Cold x (j-78) (tail a) 0 ∧ (table (a 0) 0).On x (j-78) := by
  obtain ⟨f,i,hi,w⟩ := h
  obtain ⟨g,c,d⟩ := align (a 0) ⟨i,hi⟩
  refine ⟨f.more,i,g,?_⟩
  change (table (a 0) 0).width i=seam.width i+78 at c
  change (table (a 0) 0).value i=2^78*seam.value i+block (a 0) at d
  have small : ∀ b, block b<2^78 := by decide +kernel
  intro k hk
  rw [c] at hk
  rw [d,Nat.testBit_two_pow_mul_add _ (small _)]
  split
  · exact f.word _ (by omega)
  rw [show j-78+↑k=j+↑(k-78) by omega]
  exact w _ (by omega)

theorem Warm.strip (h : Warm x j a) (t : Nat) (ht : t≤68) :
    Cold (frame x t) (j-78) (tail a) t ∧ (table (a 0) t).On (frame x t) (j-78) := by
  induction t with
  | zero => rw [Ruler.origin];exact h.enter
  | succ t ih =>
    obtain ⟨f,i,hi,w⟩ := ih (by omega)
    have ok : (table (a 0) t).check (table (a 0) (t+1)) t=true := verified (a 0) ⟨t,ht⟩
    have z := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    rw [Stage.test,Bool.and_eq_true,decide_eq_true_eq] at z
    exact ⟨f.next w z.1.1 z.1.2, Stage.sound z.2 w⟩

private theorem terminal : ∀ b, (table b 68).count=seam.count ∧
    ∀ i : Fin (table b 68).count, (table b 68).width i.val=seam.width i.val ∧
      (table b 68).value i.val=seam.value i.val := by
  decide +kernel

theorem Warm.next (h : Warm x j a) :
    Warm (frame x 68) (j-78) (tail a) := by
  obtain ⟨f,i,hi,w⟩ := h.strip 68 (by decide)
  have ok := terminal (a 0)
  obtain ⟨u,v⟩ := ok.2 ⟨i,hi⟩
  dsimp only at u v
  rw [u,v] at w
  rw [ok.1] at hi
  exact ⟨f,i,hi,w⟩

theorem Warm.travel (h : Warm x j a) (n : Nat) :
    Warm (frame x (68*n)) (j-78*n) (fun i => a (i+n)) := by
  induction n with
  | zero => simpa [Ruler.origin] using h
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add,show j-78*↑(n+1)=j-78*↑n-78 by omega,
      show (fun i => a (i+(n+1)))=tail (fun i => a (i+n)) by funext i;unfold tail;congr 1;omega]
    exact ih.next

def Installed (x : Row) (j : Int) (a : Data) :=
  Cold x j a 0 ∧ Strip x j 234 (initial false)

theorem Installed.approach (h : Installed x j a) (t : Nat) (ht : t≤68) :
    Cold (frame x t) j a t ∧ Strip (frame x t) j (234-2*t) (seedRun false t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    obtain ⟨f,w⟩ := ih (by omega)
    obtain ⟨l,g⟩ := guard false ⟨t,ht⟩
    refine ⟨f.next w l g,?_⟩
    rw [show 234-2*(t+1)=234-2*t-2 by omega]
    exact w.next

theorem Installed.wake (h : Installed x j a) : Warm (frame x 68) j a := by
  obtain ⟨f,g⟩ := h.approach 68 (by decide)
  have ok : 4<seam.count ∧ seam.width 4≤234-2*68 ∧
      (seedRun false 68)%2^(seam.width 4)=seam.value 4 := by decide +kernel
  exact ⟨f,4,ok.1,g.trim ok.2.1 ok.2.2⟩

end Rule30.HiddenTile.Relay
