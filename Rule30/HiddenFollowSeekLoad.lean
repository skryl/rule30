import Rule30.HiddenFollowSeek

/-!
Infinitely many sites can be designated for a destructive clear at
installation. Each clear has a fixed address, independent of the data.
A slot whose stored bit is already zero stays exactly as it was.
-/
namespace Rule30.HiddenFollow.Phase.Seek
open HiddenTile
open Bridge (Arrival)
open Ruler (frame)

abbrev Bits := Nat → Bool
def home (k : Nat) : Int := 161+31671*↑k
def index (i : Int) := (i-161).toNat/31671
def cell (b : Bool) := place (fun _ => false) 31671 4 (program b)
def stock (f : Bits) : Row := fun i =>
  if i<161 then Tap.background 4 (160-i).toNat
  else cell (f (index i)) ((i-161)%31671)
def clearAt (x : Row) (a : Bits) : Row := fun i =>
  if i=pin (home (index i)) ∧ a (index i)=true then false else x i
def load (f a : Bits) := clearAt (stock f) a
def ask (k : Nat) : Bits := fun i => decide (i=k)
def selected (f a : Bits) (k : Nat) := f k=true ∧ a k=true

def Filled (x : Row) (f : Bits) :=
  (∀k,Stored x (home k) (f k)) ∧ Tap.Supply x 161 4

variable {x y : Row} {j : Int} {k i : Nat} {f a : Bits} {b : Bool}

theorem stride (k : Nat) : home (k+1)=home k+31671 := by unfold home;omega
theorem number {i : Int} (l : home k≤i) (r : i<home k+31671) : index i=k := by
  unfold index home at *
  omega

theorem shift {p : Nat} {v : List Bool} (h : Cold x j p v) (m : Int) :
    Cold (fun i => x (i-m)) (j+m) p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons c v ih =>
    rw [Cold] at h ⊢
    rw [show j+m-↑(span c)=j-↑(span c)+m by omega]
    refine ⟨fun i l => ?_,ih h.2⟩
    dsimp only
    rw [show j-↑(span c)+m+↑i-m=j-↑(span c)+↑i by omega]
    exact h.1 i l

theorem stock_slot (f : Bits) (k : Nat) : Stored (stock f) (home k) (f k) := by
  have h : Cold (cell (f k)) 31671 4 (program (f k)) := cold _ _ _ _
  have s := shift h (home k)
  rw [Int.add_comm] at s
  refine window s (fun i l r => ?_)
  rw [(equal (f k)).1] at l
  have v := number (k:=k) (i:=i) (by omega) r
  unfold home at *
  rw [stock,if_neg (by omega),v,show (i-161)%31671=i-(161+31671*↑k) by omega]

theorem filled (f : Bits) : Filled (stock f) f := by
  refine ⟨stock_slot f,Tap.supply ?_⟩
  intro i l
  rw [stock,if_pos l]
  rfl

theorem raw (f : Bits) (k : Nat) : stock f (pin (home k))=f k :=
  (stock_slot f k).read

theorem single (f : Bits) (k : Nat) :
    load f (ask k)=Relay.put (stock f) (pin (home k)) false := by
  funext i
  simp only [load,clearAt,Relay.put,ask,decide_eq_true_eq]
  by_cases e : i=pin (home k)
  · have w : index i=k := number (by rw [e,pin];omega) (by rw [e,pin];omega)
    rw [w,if_pos ⟨e,rfl⟩,if_pos e]
  rw [if_neg (by rintro ⟨h,rfl⟩;contradiction),if_neg e]

theorem earlier (h : Filled x f) (d : ¬selected f a k) :
    Stored (clearAt x a) (home k) (f k) := by
  refine window (h.1 k) (fun i l r => ?_)
  rw [(equal _).1] at l
  rw [clearAt,number (by omega : home k≤i) r]
  split
  · rename_i g
    rw [g.1,(h.1 k).read]
    exact Bool.eq_false_iff.mpr fun v => d ⟨v,g.2⟩
  rfl

theorem emit (h : Filled x f) (d : selected f a k) :
    Arrival (clearAt x a) (home k) 4 State.base 6732 := by
  have b := h.1 k
  rw [d.1] at b
  refine b.launch (fun i l r => ?_)
  simp only [clearAt,number l r,d.2,and_true]

theorem left (f a : Bits) (i : Int) (l : i<161) :
    load f a i=Tap.background 4 (160-i).toNat := by
  rw [load,clearAt,if_neg (by unfold pin home;omega),stock,if_pos l]

theorem right (f a : Bits) (n : Nat) (z : ∀ i,n≤i → f i=false)
    (i : Int) (l : home n≤i) : load f a i=cell false ((i-161)%31671) := by
  have u : n≤index i := by unfold home index at *;omega
  have m : stock f i=cell false ((i-161)%31671) := by
    rw [stock,if_neg (by unfold home at *;omega),z _ u]
  rw [←m,load,clearAt]
  split
  · rename_i g
    exact (congrArg (stock f) g.1 |>.trans ((raw f _).trans (z _ u))).symm
  rfl

end Rule30.HiddenFollow.Phase.Seek
