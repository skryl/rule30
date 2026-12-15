import Rule30.WatchHeadCanalLatchSource

/-! A two-tick raw header of arbitrary length. The repeated
appendant never changes the two boundary columns seen by the
western trajectory. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Flare
open Ruler (frame)
open Fast (Clock)
open Dual (copies)

def length (n : Nat) := 4*(n+1)+1
def one (n k : Nat) := decide (k≤length n ∧ (k=0 ∨ k%2=1))
def zero (n k : Nat) := decide (k≤length n ∧ (k=length n ∨ k≠0 ∧ k%2=0))
def seed (n : Nat) : Row := fun i =>
  if i<Flare.site 0 then bit (47+(i-Flare.site 0)) else zero n (i-Flare.site 0).toNat

variable (n : Nat)

private theorem alternate (k : Nat) :
    localRule (zero n k) (zero n (k+1)) (zero n (k+2))=one n k ∧
    localRule (one n k) (one n (k+1)) (one n (k+2))=zero n k := by
  have g : ∀ a b c d : Bool,localRule a b c=d ↔
      (a=true ↔ ((b=true ∨ c=true) ↔ d=false)) := by decide
  rw [g,g]
  unfold zero one length
  simp only [decide_eq_false_iff_not,decide_eq_true_eq]
  omega

theorem startBit (k : Nat) : seed n (Flare.site 0+↑k)=zero n k := by
  rw [seed,if_neg (by omega),show (Flare.site 0+↑k-Flare.site 0).toNat=k by omega]

theorem header (k : Nat) : frame (seed n) 1 (Flare.site 0+↑k)=one n k := by
  rw [frame,run,run,step,Int.natCast_one,Int.add_sub_cancel,
    show Flare.site 0+↑k+1=Flare.site 0+↑(k+1:Nat) by omega,
    show Flare.site 0+↑(k+1:Nat)+1=Flare.site 0+↑(k+2:Nat) by omega,
    startBit,startBit,startBit,(alternate n k).1]

theorem update (x : Row) (t : Nat) (r : Int) :
    frame x (t+1) r=localRule (frame x t r) (frame x t (r+1)) (frame x t (r+2)) := by
  rw [frame,run,step,frame,frame,frame]
  congr 2 <;> omega

theorem returned : ∀ i≥Flare.site 0,frame (seed n) 2 i=seed n i := by
  intro i h
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=Flare.site 0+↑k := ⟨(i-Flare.site 0).toNat,by omega⟩
  rw [show 2=1+1 from rfl,update,startBit,header,
    show Flare.site 0+↑k+1=Flare.site 0+↑(k+1:Nat) by omega,
    show Flare.site 0+↑k+2=Flare.site 0+↑(k+2:Nat) by omega,
    header,header,(alternate n k).2]

theorem baseSeed : Base (seed n) (Flare.site 0) 47 :=
  fun _ hi => if_pos hi

def origin : Clock where
  x := seed n
  d := Flare.site 0
  P := 2
  E := 0
  H := returned n
  B k := (Flare.site 0-Flare.inspect (Flare.site 0) (2^(1+k))).toNat
  L k := by
    have g := Flare.interior (Flare.site 0) (2^(1+k))
    rw [show 2*2^k=2^(1+k) by rw [Nat.pow_add,Nat.pow_one],
      show Flare.site 0-↑(Flare.site 0-Flare.inspect (Flare.site 0) (2^(1+k))).toNat=
        Flare.inspect (Flare.site 0) (2^(1+k)) by omega]
    exact (baseSeed n).changed _

theorem copied : Fast.raw (program n)=true::copies (n+1) := by
  change [true]++(copies (n+1)++[])=_
  rw [List.append_nil];rfl

private theorem digit (k : Nat) (l : k<(copies n).length) :
    (copies n)[k]=decide (k%2=1) := by
  induction n generalizing k with
  | zero => simp [copies] at l
  | succ n ih =>
    simp only [copies] at l ⊢
    by_cases h : k<4
    · rw [List.getElem_append_left (show k<Dual.block.length from h)]
      rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
    rw [List.getElem_append_right (show Dual.block.length≤k from by change 4≤_;omega),ih]
    have : Dual.block.length=4 := rfl
    congr 2;omega

theorem loaded : (origin n).Loaded (program n) := by
  unfold Clock.Loaded
  rw [copied]
  apply List.ext_getElem
  · exact List.length_ofFn
  intro k h l
  unfold Clock.table
  rw [List.getElem_ofFn]
  change frame (seed n) 1 (Flare.site 0+1+↑k)=_
  rw [show Flare.site 0+1+↑k=Flare.site 0+↑(k+1:Nat) by omega,header]
  cases k
  · simp [one,length]
  case succ k =>
    rw [List.getElem_cons_succ,digit]
    rw [List.length_cons,Dual.size] at l
    unfold one length
    congr 1
    apply propext;omega

end Rule30.Cable.Latch
